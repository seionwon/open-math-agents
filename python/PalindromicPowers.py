"""Exact decimal palindrome search for all perfect powers of exponent at least five."""
from math import isqrt
import sys

def iroot(n, d):
    """Floor of the real d-th root, by decreasing integer Newton iteration."""
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + d - 1) // d)
    while True:
        y = ((d-1)*x + n//(x**(d-1)))//d
        if y >= x:
            return x
        x = y

def palindrome(value):
    text = str(value)
    return text == text[::-1]

def exponent_basis(digits):
    limit = (10**digits-1).bit_length()-1
    return sorted({d for d in (6,8,9) if d <= limit} | {
        d for d in range(5,limit+1) if all(d%f for f in range(2,isqrt(d)+1))})

def classes(d, width):
    modulus = 10**width
    by_prefix = {}
    for r in range(modulus):
        if r%10:
            suffix = pow(r,d,modulus)
            prefix = int(str(suffix).zfill(width)[::-1])
            by_prefix.setdefault(prefix,[]).append(r)
    return by_prefix

def search(d, digits, force_blocks=False):
    matches = []
    tested = 0
    last_width, blocks = 0, {}
    for length in range(1,digits+1):
        start = max(2,iroot(10**(length-1)-1,d)+1)
        stop = iroot(10**length-1,d)
        if start > stop:
            continue
        if stop-start < 20000 and not force_blocks:
            for n in range(start,stop+1):
                if n%10:
                    tested += 1
                    if palindrome(n**d):
                        matches.append(n)
            continue
        width = max(1,min(length,(length+d)//(2*d)))
        modulus = 10**width
        scale = 10**(length-width)
        if width != last_width:
            blocks = classes(d,width)
            last_width = width
        for prefix,residues in blocks.items():
            lo = max(start,iroot(prefix*scale-1,d)+1)
            hi = min(stop,iroot((prefix+1)*scale-1,d))
            if lo > hi:
                continue
            for r in residues:
                first = lo + (r-lo)%modulus
                for n in range(first,hi+1,modulus):
                    tested += 1
                    if palindrome(n**d):
                        matches.append(n)
    return sorted(matches), tested

def selftest():
    for d in range(2,16):
        for n in (*range(80),99,1000):
            for t in (n**d,max(0,n**d-1),n**d+1):
                v=iroot(t,d)
                assert v**d <= t < (v+1)**d
    for d in (2,3,4,5,6,7):
        digits = 8 if d==2 else 12
        expected = [n for n in range(2,iroot(10**digits-1,d)+1) if palindrome(n**d)]
        found,_ = search(d,digits,True)
        assert found == expected, (d,found,expected)
    assert palindrome(26**2) and palindrome(2201**3) and palindrome(101**4)

if __name__ == '__main__':
    digits = int(sys.argv[1]) if len(sys.argv)>1 else 60
    selftest()
    total = 0
    all_matches = []
    for d in exponent_basis(digits):
        found,tested = search(d,digits)
        total += tested
        all_matches.extend((n,d) for n in found)
        print(d,tested,found,flush=True)
    print('decimal digits',digits,'candidate powers tested',total,'matches',all_matches)
