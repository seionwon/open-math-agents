"""Moments of the squared W2 error of a repeatedly fitted univariate Gaussian.

Run with mpmath. The optional independent Monte Carlo check also uses NumPy.
Sample sizes are in chronological order. Times and moments use original
standard deviation one; multiply mean by sigma² and variance by sigma⁴.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from math import comb
import mpmath as mp


@lru_cache(maxsize=None)
def chi_moment(size, degree):
    if size < 2:
        raise ValueError("Unbiased sample variance requires a sample of size at least two.")
    shape = mp.mpf(size - 1) / 2
    if degree == 0:
        return mp.mpf(1)
    if degree >= 2:
        return (1 + (degree - 2) / (2 * shape)) * chi_moment(size, degree - 2)
    return mp.exp(mp.loggamma(shape + mp.mpf("0.5")) - mp.loggamma(shape)) / mp.sqrt(shape)


def risks(schedule):
    """Propagate seven moments of the latent conditional mean variance and scale."""
    first = third = fourth = mp.mpf(1)
    avg_a = square_a = a_scale = a_sq_scale = mp.mpf(0)
    for size in schedule:
        h = mp.mpf(1) / size
        square_a += 2*h*a_sq_scale + h*h*fourth
        a_scale = chi_moment(size, 1) * (a_scale + h*third)
        a_sq_scale += h*fourth
        avg_a += h
        first *= chi_moment(size, 1)
        third *= chi_moment(size, 3)
        fourth *= chi_moment(size, 4)
    mean = avg_a + 2*(1-first)
    second = 3*square_a + 2*(a_sq_scale-2*a_scale+avg_a) + fourth-4*third-4*first+7
    return mean, second-mean*mean


def mixed_table_risks(schedule):
    """Independent polynomial expansion in (location error, current scale)."""
    table = {(a,b): mp.mpf(a == 0) for a in range(5) for b in range(5-a)}
    normal = (1,0,1,0,3)
    for size in schedule:
        innovation_scale = 1 / mp.sqrt(size)
        table = {(a,b): chi_moment(size,b) * sum(comb(a,k) * innovation_scale**k *
                    table[a-k,b+k] * normal[k] for k in range(a+1)) for a,b in table}
    loss = ((1,2,0),(1,0,2),(-2,0,1),(1,0,0))
    mean = sum(c*table[i,j] for c,i,j in loss)
    second = sum(c*d*table[i+k,j+l] for c,i,j in loss for d,k,l in loss)
    return mean, second-mean*mean


def limiting_risks(s):
    mean = s+2*(1-mp.exp(-s/4))
    second = (7*mp.exp(2*s)+9)/2-s-8*mp.exp(3*s/4)
    return mean, second-mean**2


def check():
    count = 0
    for length in range(5):
        for schedule in product((2, 3, 7, 25), repeat=length):
            seven = risks(schedule)
            table = mixed_table_risks(schedule)
            assert all(mp.almosteq(a,b,abs_eps=mp.mpf("1e-45")) for a,b in zip(seven,table)), schedule
            count += 1
    print(f"{count} schedules agree with the independent mixed-moment calculation.")
    print("Small-noise schedule (M,2M,3M), mean residual / S³, variance / S²")
    for size in (100, 1000, 10000, 100000):
        schedule = (size,2*size,3*size)
        s = sum(mp.mpf(1)/m for m in schedule)
        d = sum((mp.mpf(1)/m)**2 for m in schedule)
        mean, var = risks(schedule)
        print(size, mp.nstr((mean-(3*s/2+d/2-s**2/16))/s**3,12), mp.nstr(var/s**2,12))
    print("Cumulative time 1/2, equal steps: mean, variance")
    for length in (10,100,1000,10000):
        result = risks([2*length]*length)
        print(length, *(mp.nstr(x,12) for x in result))
    print("limit", *(mp.nstr(x,12) for x in limiting_risks(mp.mpf("0.5"))))


def simulate(schedule, paths, seed=472380):
    import numpy as np
    rng = np.random.default_rng(seed)
    offset = np.zeros(paths)
    scale = np.ones(paths)
    for size in schedule:
        offset += scale * rng.normal(size=paths) / np.sqrt(size)
        scale *= np.sqrt(rng.chisquare(size-1, size=paths)/(size-1))
    loss = offset**2 + (scale-1)**2
    target = tuple(map(float,risks(schedule)))
    vals = (loss.mean(),loss.var())
    uncertainty = (loss.std()/np.sqrt(paths),
                   np.std((loss-loss.mean())**2)/np.sqrt(paths))
    print("Independent Gaussian fits (schedule, paths):", schedule, paths)
    for name, exact, estimate, se in zip(("mean","variance"),target,vals,uncertainty):
        print(f"{name}: exact {exact:.8f}; observed {estimate:.8f}; Monte Carlo SE {se:.8f}")
        assert abs(estimate-exact) < 6*se


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--simulate", type=int, metavar="PATHS")
    options = parser.parse_args()
    mp.mp.dps = 65
    check()
    if options.simulate:
        simulate((20,50,80,40),options.simulate)
