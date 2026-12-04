"""Proportional-rank profile of normalized Gaussian Gram–Schmidt residuals.

With --simulate, NumPy compares the predicted moments with independent
Gaussian sketches. Without it the scalar constants need only the standard
library. Optional --reciprocal evaluates the reciprocal-moment integrals
using SciPy. At finite dimension these integrals approximate the residual.
"""
import argparse
from math import expm1, fsum, log1p, pi, sqrt


def profile(rho):
    """Solve c/(exp(c)-1)=rho for the positive root."""
    if not 0 < rho < 1:
        raise ValueError("the proportional limit needs a rank fraction between zero and one")

    def ratio(value):
        if value < 1e-5:
            return 1 - value / 2 + value * value / 12
        if value > 50:
            from math import exp
            return value * exp(-value) / (1 - exp(-value))
        return value / expm1(value)

    lower, upper = 0.0, 1.0
    while ratio(upper) > rho:
        upper *= 2
    for _ in range(110):
        center = (lower + upper) / 2
        if ratio(center) > rho:
            lower = center
        else:
            upper = center
    return (lower + upper) / 2


def reciprocal(dimension, order):
    """E[B^(-order)] for B=sum_j g_j^2/j via its Laplace transform."""
    from scipy.integrate import quad
    from scipy.special import gammaln
    from math import exp, gamma

    if dimension <= 2 * order:
        raise ValueError("inverse moment diverges in this dimension")
    harmonic = fsum(1 / j for j in range(1, dimension + 1))

    def integrand(scaled_t):
        t = scaled_t / harmonic
        if t <= dimension:
            laplace_log = (gammaln(dimension + 1) + gammaln(1 + 2 * t)
                           - gammaln(dimension + 1 + 2 * t)) / 2
        else:
            laplace_log = -fsum(log1p(2 * t / j) for j in range(1, dimension + 1)) / 2
        return exp(laplace_log) * scaled_t ** (order - 1)

    integral, _ = quad(integrand, 0, float("inf"), epsabs=2e-11, epsrel=2e-11)
    return integral / (gamma(order) * harmonic ** order)


def simulations(dimension, ranks, sketches, probes, seed):
    import numpy as np

    random = np.random.default_rng(seed)
    scale = (1 / np.sqrt(np.arange(1, dimension + 1)))[:, None]
    samples = {k: [] for k in ranks}
    traces = {k: [] for k in ranks}
    for _ in range(sketches):
        data = scale * random.standard_normal((dimension, max(ranks)))
        orthogonal, _ = np.linalg.qr(data, mode="reduced")
        probe = scale * random.standard_normal((dimension, probes))
        full = np.sum(probe ** 2, axis=0)
        projections = np.cumsum((orthogonal.T @ probe) ** 2, axis=0)
        for k in ranks:
            complement = 1 - np.sum(orthogonal[:, :k] ** 2, axis=1)
            traces[k].append(float(np.sum(scale[:, 0] ** 2 * complement)))
            samples[k].append(1 - projections[k - 1] / full)
    return {k: (float(np.mean(traces[k])),
                float(np.mean(np.concatenate(samples[k]))),
                float(np.std(np.concatenate(samples[k]), ddof=1))) for k in ranks}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dimension", type=int)
    parser.add_argument("ranks", type=int, nargs="+")
    parser.add_argument("--reciprocal", action="store_true")
    parser.add_argument("--simulate", action="store_true")
    parser.add_argument("--sketches", type=int, default=8)
    parser.add_argument("--probes", type=int, default=256)
    parser.add_argument("--seed", type=int, default=427468)
    args = parser.parse_args()
    d = args.dimension
    if (d < 2 or any(k < 1 or k >= d for k in args.ranks)
            or args.sketches < 1 or args.probes < 2):
        parser.error("need 1 <= rank < dimension, at least one sketch, and at least two probes")
    if args.reciprocal and d <= 4:
        parser.error("the reciprocal variance needs dimension greater than four")
    harmonic = fsum(1 / j for j in range(1, d + 1))
    moments = [reciprocal(d, p) for p in (1, 2)] if args.reciprocal else []
    empirical = (simulations(d, args.ranks, args.sketches, args.probes, args.seed)
                 if args.simulate else {})
    header = ["d", "k", "c", "leading_mean", "leading_sd"]
    if moments:
        header.extend(["reciprocal_mean", "reciprocal_sd"])
    if empirical:
        header.extend(["observed_trace", "observed_mean", "observed_sd"])
    print(",".join(header))
    for k in args.ranks:
        c = profile(k / d)
        row = [c, c / harmonic, c * pi / sqrt(3) / harmonic ** 2]
        if moments:
            row.extend([c * moments[0], c * sqrt(max(0, moments[1] - moments[0] ** 2))])
        if empirical:
            row.extend(empirical[k])
        print(f"{d},{k}," + ",".join(f"{value:.9g}" for value in row))


if __name__ == "__main__":
    main()
