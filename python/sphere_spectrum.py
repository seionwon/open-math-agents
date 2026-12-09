"""Reproduce finite row identities, independent quadratures and counterexamples for MO 391248."""
from fractions import Fraction
from math import comb, cos, exp, expm1, fsum, gamma, pi, prod, sin
from scipy.integrate import quad
from scipy.special import betaln, eval_jacobi, ive


def multiplicity(d, degree):
    return comb(d + degree - 2, degree) + (comb(d + degree - 3, degree - 1) if degree else 0)


def polynomial_level(d, j, degree):
    b = d - 1
    initial = prod(Fraction(b + 2*i, 2*(b + i)) for i in range(j))
    return initial * prod(Fraction(max(j-i, 0), b+j+i) for i in range(degree))


def radial_moment(d, degree, exponent):
    a = (d-1)/2
    beta_moment = exp(betaln(a+exponent, a)-betaln(a, a))
    return beta_moment * prod((i-exponent)/(2*a+exponent+i) for i in range(degree))


def spectrum(d, c, beta, degree, terms=80):
    """Alternating exponential series. Use quadrature or extra precision for large c*2**beta."""
    A = c * 2**beta
    factor = 1.0
    summands = []
    for r in range(terms):
        summands.append(factor * radial_moment(d, degree, beta*r/2))
        factor *= -A / (r+1)
    return fsum(summands)


def quadrature(d, c, beta, degree):
    a = (d-1)/2
    at_one = eval_jacobi(degree, a-1, a-1, 1)
    integral, err = quad(
        lambda theta: exp(-c*(2*sin(theta/2))**beta) *
        eval_jacobi(degree, a-1, a-1, cos(theta))/at_one * sin(theta)**(d-2),
        0, pi, epsabs=3e-13, epsrel=3e-13, limit=180)
    return integral / exp(betaln(0.5, a))


def gram_witness(c, beta):
    p = beta/2
    h = 0.5
    while True:
        a = (4-h)**p
        q = c*h**p
        if 4-a+q*a*a < 0:
            return h, -8*expm1(-q)+2*expm1(-q*a)
        h /= 2


if __name__ == "__main__":
    row_count = 0
    for d in range(2, 14):
        for j in range(28):
            row = [polynomial_level(d, j, l) for l in range(j+2)]
            assert sum(multiplicity(d, l)*v for l, v in enumerate(row)) == 1
            assert all(v > w for v, w in zip(row, row[1:]))
            row_count += 1
    count = 0
    largest_error = 0.0
    for d in (2, 3, 4, 7):
        for beta in (1, 1.4, 2, 2.6, 3.3):
            for c in (0.15, 0.6):
                for l in range(10):
                    value = spectrum(d, c, beta, l)
                    reference = quadrature(d, c, beta, l)
                    largest_error = max(largest_error, abs(value-reference))
                    assert abs(value-reference) < 8e-12
                    if beta == 2:
                        gaussian = gamma(d/2)*c**(1-d/2)*ive(l+d/2-1, 2*c)
                        assert abs(gaussian-value) < 2e-13
                    count += 1
    witnesses = [(c, beta, *gram_witness(c, beta))
                 for c in (0.05, 0.5, 5, 50) for beta in (2.01, 2.2, 3, 4, 8)]
    assert all(value < 0 for _, _, _, value in witnesses)
    print(f'{row_count} rational trace rows, {count} independent quadratures, '
          f'largest absolute error {largest_error:.3g}, {len(witnesses)} negative Gram forms')
    print('d=3, c=0.6, beta=1, first four degree eigenvalues:',
          [spectrum(3, 0.6, 1, l) for l in range(4)])
    print('d=3, c=0.15, beta=3, first negative degree among l=0,...,9:',
          next(l for l in range(10) if spectrum(3, 0.15, 3, l) < 0))
