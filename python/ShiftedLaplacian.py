"""Matrix-free preconditioning for D - S B S.T + c I, with real symmetric B.

Build the operators once and reuse them in solves with different right-hand sides.
The caller supplies a graph Laplacian (or another positive semidefinite L).
"""
from dataclasses import dataclass

import numpy as np
from scipy.sparse.linalg import LinearOperator, aslinearoperator, eigsh


@dataclass
class PreconditionedLaplacian:
    system: LinearOperator
    inverse_preconditioner: LinearOperator
    retained_ritz_values: np.ndarray
    scaled_residual_frobenius: float


def prepare(diagonal, s, b, shift, rank, *, tolerance=1e-10, start=None):
    """Construct a shifted system and a reusable low-rank inverse preconditioner.

    rank counts largest algebraic eigenvalues of the symmetrically scaled update.
    Setting it to zero gives plain diagonal scaling. Neither L nor an inverse is
    formed. The stored selected eigenvectors require n*rank floating-point entries.
    """
    d = np.asarray(diagonal, dtype=float)
    s = aslinearoperator(s)
    b = aslinearoperator(b)
    if d.ndim != 1 or not np.isfinite(d).all() or (d < 0).any():
        raise ValueError('The diagonal must be a finite, nonnegative vector.')
    n = len(d)
    if s.shape[0] != n or b.shape != (s.shape[1], s.shape[1]):
        raise ValueError('The factor dimensions must match D - S B S.T.')
    if not (np.isfinite(shift) and shift > 0 and 0 <= rank < n and isinstance(rank, (int, np.integer))):
        raise ValueError('Use a positive finite shift and an integer rank in [0,n).')
    shifted_diagonal = d + shift
    t = 1 / np.sqrt(shifted_diagonal)

    def update(x):
        return s.matvec(b.matvec(s.rmatvec(x)))

    def system_vec(x):
        x = np.asarray(x).reshape(n)
        return shifted_diagonal * x - update(x)

    def normalized_vec(x):
        x = np.asarray(x).reshape(n)
        return t * update(t * x)

    normalized = LinearOperator((n, n), matvec=normalized_vec, rmatvec=normalized_vec, dtype=float)
    if rank:
        _, vectors = eigsh(normalized, k=rank, which='LA', tol=tolerance, v0=start)
        vectors, _ = np.linalg.qr(vectors, mode='reduced')
        # Recompute the small Rayleigh quotient in the orthonormal basis. This
        # also handles repeated or clustered selected eigenvalues.
        applied = normalized.matmat(vectors)
        projected = vectors.T @ applied
        values, rotations = np.linalg.eigh((projected + projected.T) / 2)
        vectors = vectors @ rotations
        residual = applied @ rotations - vectors * values
        if np.any(values >= 1):
            raise ValueError('A retained normalized mode reaches one; check the PSD and shift assumptions or numerical precision.')
        gaps = 1 - values
        increments = values / gaps
        residual_bound = float(np.linalg.norm(residual / np.sqrt(gaps), ord='fro'))
    else:
        values = np.empty(0)
        vectors = np.empty((n, 0))
        increments = np.empty(0)
        residual_bound = 0.0

    def precondition(x):
        z = t * np.asarray(x).reshape(n)
        return t * (z + vectors @ (increments * (vectors.T @ z)))

    system = LinearOperator((n, n), matvec=system_vec, rmatvec=system_vec, dtype=float)
    inverse = LinearOperator((n, n), matvec=precondition, rmatvec=precondition, dtype=float)
    return PreconditionedLaplacian(system, inverse, values, residual_bound)


def cycle_demo():
    from scipy.sparse import coo_matrix, eye
    from scipy.sparse.linalg import cg
    from scipy.linalg import eigvalsh

    n = 8
    sites = np.arange(n)
    s = coo_matrix((np.ones(2*n), (np.r_[sites, (sites+1) % n], np.r_[sites, sites])), shape=(n,n)).tocsr()
    d = np.full(n, 4.0)
    b = eye(n, format='csr')
    rhs = np.random.default_rng(23).standard_normal(n)
    for rank, exact_condition in ((0,5.0),(3,5/3)):
        data = prepare(d, s, b, 1.0, rank, start=rhs)
        x, info = cg(data.system, rhs, M=data.inverse_preconditioner, rtol=1e-12, atol=0.0)
        if info != 0:
            raise RuntimeError(f'CG returned {info}')
        eye_n = np.eye(n)
        m = data.system.matmat(eye_n)
        pinv = data.inverse_preconditioner.matmat(eye_n)
        chol = np.linalg.cholesky(pinv)
        spectrum = eigvalsh(chol.T @ m @ chol)
        condition = spectrum[-1] / spectrum[0]
        residual = np.linalg.norm(data.system @ x - rhs) / np.linalg.norm(rhs)
        assert np.isclose(condition, exact_condition) and residual < 1e-11
        print(f'rank {rank}: condition {condition:.10f}, relative residual {residual:.3g}, '
              f'scaled Ritz residual bound {data.scaled_residual_frobenius:.3g}')


if __name__ == '__main__':
    cycle_demo()
