import heapq
from array import array
from math import isqrt

def prefix(length, limit):
    """Exact greedy recursion with a minimum heap and scheduled eligibility checks."""
    factor = array('I', range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if factor[p] == p:
            for x in range(p*p, limit + 1, p):
                if factor[x] == x:
                    factor[x] = p
    last = array('I', [0]) * (limit + 1)
    used = bytearray(limit + 1)
    terms = array('I', [0])
    ready, waiting = [], []
    unseen = least_power = 1
    rows = []
    for n in range(1, length + 1):
        while waiting and waiting[0][0] <= n:
            _, value = heapq.heappop(waiting)
            heapq.heappush(ready, value)
        while True:
            if ready and ready[0] < unseen:
                value = heapq.heappop(ready)
            else:
                value = unseen
                unseen += 1
            if value > limit:
                raise ValueError("Increase the computed factor table.")
            factors = []
            x = value
            while x > 1:
                p = factor[x]
                factors.append(p)
                while x % p == 0:
                    x //= p
            due = 1 + 2 * max((last[p] for p in factors), default=0)
            if due <= n:
                break
            heapq.heappush(waiting, (due, value))
        terms.append(value)
        used[value] = True
        for p in factors:
            last[p] = n
        while least_power <= limit and used[least_power]:
            least_power *= 2
        if n % 2 == 0 and terms[n//2] % 2 == 0:
            rows.append((n//2, terms[n//2], least_power, value))
    return terms, rows

if __name__ == '__main__':
    terms, rows = prefix(100000, 1600000)
    expected = [1,2,3,5,4,7,9,11,13,17,8,19,23,25,21,29,31,37,41,43,47,53,16,59]
    assert list(terms[1:1+len(expected)]) == expected
    evens = [j for j in range(1, len(terms)) if terms[j] % 2 == 0]
    assert evens == [3*(2**k)-1 for k in range(len(evens))]
    assert all(power <= preceding for _,_,power,preceding in rows)
    print('terms',len(terms)-1,'evens',len(evens),'eligible releases checked',len(rows),'max',max(terms))
    for row in rows: print(*row)
