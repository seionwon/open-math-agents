"""Certified stationary effective variance for Gaussian steps with variance
a(x)=2+cos(2*pi*x/L).  Fourier equations use the full transition kernel.
The Bessel tail bound controls the omitted stationary modes. Requires python-flint.
"""
from flint import arb, arb_mat, ctx

ctx.prec = 156


def stationary_diffusivity(period, digits=11):
    L = arb(period)
    tau = 2*arb.pi()**2/L**2
    contraction = (-tau).exp()
    N = 1
    while not (-(N+1)**2*tau).exp()/(1-contraction) < arb(10)**(-digits-3):
        N += 1
    matrix = arb_mat(N,N)
    right = arb_mat(N,1)
    for k in range(1,N+1):
        t = k*k*tau
        factor = (-2*t).exp()
        # c[j] is the j-th Fourier coefficient of exp(-t*(2+cos(theta))).
        c = [(-1)**j*factor*t.bessel_i(j) for j in range(k+N+1)]
        right[k-1,0] = c[k]
        for r in range(1,N+1):
            matrix[k-1,r-1] = int(k==r) - c[abs(k-r)] - c[k+r]
    finite = matrix.solve(right)[0,0]
    omitted = (-(N+1)**2*tau).exp()/(1-contraction)
    return (2+finite+arb(0,omitted.upper())), N


def outward(x, digits, lower):
    y = x*10**digits
    n = int((y.lower().floor() if lower else y.upper().ceil()).unique_fmpz())
    return f"{n//10**digits}.{n%10**digits:0{digits}d}"


if __name__ == "__main__":
    harmonic = arb(3).sqrt()
    correction = 3*arb.pi()**2*(2/harmonic-1)
    print("The coefficient of L^(-2) is in",outward(correction,10,True),outward(correction,10,False))
    for L in [1,2,4,8,16,32,64]:
        value,n = stationary_diffusivity(L)
        assert value > harmonic and value < 2
        print(f"L={L}, modes={n}, variance in ({outward(value,11,True)}, {outward(value,11,False)})",flush=True)
