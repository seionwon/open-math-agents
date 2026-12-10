"""Rational certificates for the three-uniform coordinate-recovery comparison."""
from fractions import Fraction as F

def exp_minus_bounds(x):
    assert 0 <= x <= 3
    terms = [F(1)]
    for j in range(1, 25):
        terms.append(-terms[-1] * x / j)
    # Taylor remainder has the sign of the first omitted term for x >= 0.
    return sum(terms[:24]), sum(terms)

def phi_bounds(c, x):
    lo, hi = exp_minus_bounds(3*c*x*x)
    return 1-hi, 1-lo

def floor_grid(x, scale=10**6):
    return F((x*scale).__floor__(), scale)

def check():
    below, base, graph, block = map(F, ('0.924','0.925','0.930','0.932'))
    left, right = F('0.887'), F('0.888')
    assert phi_bounds(below, left)[0] > left
    assert phi_bounds(below, right)[1] < right
    # For x >= left the derivative 6*c*x*exp(-3*c*x*x) decreases.
    assert 6*below*left**2 > 1
    assert 6*below*left*exp_minus_bounds(3*below*left**2)[1] < 1
    # The excess at a fixed point x is 3cx^2 - 2cx^3 - x.
    # Its derivative 6cx(1-x)-1 is negative on this interval.
    assert left > F(1,2) and 6*below*left*(1-left) < 1
    excess = 3*below*right**2-2*below*right**3-right
    assert excess > F(38,10000)
    assert phi_bounds(base, left)[0] > left
    t = 3*base*left**2
    nu_lower = 1-(1+t)*exp_minus_bounds(t)[1]
    seed = F(63,100)
    assert nu_lower > seed
    p = seed
    bounds = []
    for j in range(8):
        p = floor_grid(phi_bounds(graph,p)[0])
        bounds.append(str(float(p)))
    gamma = F(7,8)
    assert p > gamma
    upper = block+(1-gamma)/(3*gamma**2)
    assert upper == F(36251,36750) and upper < F(987,1000)
    print('excess at c=0.924 exceeds 0.0038; frozen core at c=0.925 exceeds 0.63')
    print('eight lower bounds at c=0.930:', ' '.join(bounds))
    print('upper mean/n at k=3:', upper, float(upper))
    assert phi_bounds(base,right)[1] < right
    assert 6*base*left*exp_minus_bounds(3*base*left**2)[1] < 1
    assert 6*base*seed**2 > 1 and phi_bounds(base,seed)[0] > seed
    integrated = base*right*(2-right) + ((1-left)+(1-left)**2/(2*left))/3
    assert integrated == F(1057151827,1108750000) and integrated < F(954,1000)
    print('integrated upper bound at k=3 is at most',integrated,float(integrated))

if __name__ == '__main__':
    check()
