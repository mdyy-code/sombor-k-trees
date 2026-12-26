"""Determine the first order at which the squared path loses.

Only integer arithmetic is used for comparisons. Read the finite
verification in the article for the root-edge decomposition.
"""
from collections import Counter
from functools import cache
from itertools import combinations
from math import isqrt

UNIT = 10**12


@cache
def cost(a, b):
    """Lower endpoint for the edge weight, in units of 10**(-12)."""
    return isqrt((a*a+b*b)*UNIT**2)


def partitions(n, m, cap):
    """Nonincreasing degree lists with excess m over degree two."""
    if not m:
        yield (2,)*n
    elif n and m <= n*cap:
        for k in range(min(cap, m), 0, -1):
            for rest in partitions(n-1, m-k, k):
                yield (k+2,) + rest


def witness(n):
    """Squared path through n=17, and an explicit 18-vertex two-tree."""
    parents = [(v-2, v-1) for v in range(3,n+1)]
    if n == 18:
        parents[7:] = [(7,9), (9,10), (10,11), (11,12), (8,9),
                       (8,14), (14,15), (14,16), (15,16)]
    edges = {(1,2)}
    for v,(a,b) in enumerate(parents,3):
        assert (a,b) in edges and 1 <= a < b < v
        edges.update({(a,v), (b,v)})
    degree = Counter(v for e in edges for v in e)
    return [(degree[a],degree[b]) for a,b in combinations(range(1,n+1),2)
            if (a,b) not in edges]


def candidates(n):
    ref = sum(cost(a,b) for a,b in witness(n))
    # Remove the path-square degree list by Theorem 2 and use the
    # Euclidean bound for the rest. The target is a strict upper
    # bound for the difference between the all-pairs sum and reference.
    for d in partitions(n, 2*n-6, n-3):
        if d[-2] != 2 or d == (4,)*(n-4)+(3,3,2,2):
            continue
        target = sum(cost(a,b)+1 for a,b in combinations(d,2))-ref
        if sum(v*v for v in d)*cost(1,1) >= 2*target:
            continue
        yield d, target


def mark(d):
    return 1 << (5*(d-2))


def encode(seq):
    return sum(mark(v) for v in seq)


def subsets(d):
    codes = {0}
    for x in d:
        codes |= {t+mark(x) for t in codes}
    return codes


@cache
def radical(a,b):
    # Encode the coefficient of each squarefree radical in base 2048.
    r = a*a+b*b
    for t in range(isqrt(r),0,-1):
        if r % (t*t) == 0:
            return t << (11*(r//(t*t)))


def solve(cases):
    # Only keep multisets contained in at least one surviving degree list.
    allowed = set()
    for d in cases:
        allowed.update(subsets(d))
    high = max(d[0] for d in cases)
    assert high <= 17 and max(map(len,cases)) <= 18

    def combine(out, left, right, extra, base):
        if not left or not right:
            return
        for a, ca in left.items():
            for b, cb in right.items():
                state = a+b+extra
                if state in allowed:
                    val = (ca[0]+cb[0]+base[0], ca[1]+cb[1]+base[1])
                    if state in out and abs(out[state][0]-val[0]) <= 33:
                        assert out[state][1] == val[1], "Increase the scale"
                    if state not in out or val < out[state]:
                        out[state] = val

    @cache
    def forest(x,y,i,j,s):
        # A collection of branches on edge xy, omitting the base edge.
        if s == 0:
            return {0: (0,0)} if i == j == 0 else {}
        if not (1 <= i <= min(x-1,s) and 1 <= j <= min(y-1,s)):
            return {}
        if (x,i) > (y,j):
            return forest(y,x,j,i,s)
        out = dict(branch(x,y,i,j,s))
        for h in range(1,s):
            for a in range(max(1,i-s+h),min(i-1,h)+1):
                for b in range(max(1,j-s+h),min(j-1,h)+1):
                    f = branch(x,y,a,b,h)
                    if f:
                        combine(out,f,forest(x,y,i-a,j-b,s-h),0,(0,0))
        return out

    @cache
    def branch(x,y,i,j,s):
        # One new vertex of final degree z, with a forest on each new edge.
        out = {}
        for a in range(0,high-1):
            if bool(a) != bool(i-1):
                continue
            for b in range(0,high-1-a):
                if bool(b) != bool(j-1):
                    continue
                z = 2+a+b
                for t in range(max(i-1,a),s-max(j-1,b)):
                    f = forest(x,z,i-1,a,t)
                    if f:
                        combine(out,f,forest(y,z,j-1,b,s-1-t),mark(z),
                                (cost(x,z)+cost(y,z),radical(x,z)+radical(y,z)))
        return out

    # Every graph has a degree-two vertex. Try each possible neighbor degree.
    ties = set()
    for d, target in cases.items():
        s = len(d)-2
        for y in sorted(set(d)-{2}):
            key = encode(d)-mark(2)-mark(y)
            value = forest(2,y,1,y-1,s).get(key)
            if value is None or cost(2,y)+value[0] >= target:
                continue
            all_pairs = sum(radical(a,b) for a,b in combinations(d,2))
            exact = all_pairs-radical(2,y)-value[1]
            assert exact == sum(radical(a,b) for a,b in witness(len(d)))
            ties.add(d)
    assert ties == {(5,)*4+(4,)*8+(3,)*2+(2,)*4}
    print("Non-path degree lists attaining the maximum:", [dict(Counter(d)) for d in sorted(ties)])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    path = [2,3]+[4]*14+[3,2]
    upper = sum(cost(path[i],path[j])+1 for i,j in combinations(range(18),2) if j-i>2)
    gap = sum(cost(a,b) for a,b in witness(18))-upper
    assert gap > 246*UNIT//1000
    print("18-vertex gap exceeds", gap, "/", UNIT)
    cases = {}
    for n in range(6,19):
        items = dict(candidates(n))
        print(f"n={n}, degree lists for recursion={len(items)}")
        cases.update(items)
    solve(cases)
    print("PASS. Squared path unique for 6..17, explicit witness optimal at 18.")
