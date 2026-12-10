"""Replay all integer polynomial certificates for bounded-jump first exits.

Run with python-flint installed, alongside walk_verify_linear.py,
walk_cone_det.py and walk_flint_cones.py. No optimizer is used here.
"""
from random import Random
from pathlib import Path
import json
import sys
import walk_verify_linear as reference
from walk_flint_cones import polynomial, setup

def check_leaf(rays, coefficients, rng):
    width = len(rays[0])
    nv = width + len(rays)
    top = len(coefficients) + 1
    degree = 2*top - 1
    assert 2 <= top < width and any(coefficients)
    for i in range(width):
        assert not min(r[i] for r in rays) < 0 < max(r[i] for r in rays)
    for ray in rays:
        assert sum(ray) == sum(j*v for j,v in enumerate(ray,1)) == 0
        assert ray[0] >= 0 and -ray[1] >= 4*ray[0]
    ring, _, mass = setup(rays)
    result = ring.constant(0)
    mass_square = mass*mass
    for n, scale in enumerate(coefficients, 2):
        result = result*mass_square
        if scale:
            result += scale * polynomial(rays, n)
    assert result and min(result.coeffs()) > 0
    for i in range(width,nv):
        power = tuple(degree if j == i else 0 for j in range(nv))
        assert result[power] > 0
    weights = [2]*width + [sum(map(abs,r)) for r in rays]
    for _ in range(3):
        x = [rng.randrange(-3,7) for _ in range(nv)]
        total = sum(a*b for a,b in zip(x,weights))
        check = sum(c*reference.direct(rays,x,n)*total**(2*(top-n))
                    for n,c in enumerate(coefficients,2))
        assert result(*x) == check
    return top, len(result)

if __name__ == '__main__':
    reference.check_leaf = check_leaf
    reference.verify(sys.argv[1])
