"""Reproducible finite checks for the article, standard Python 3.10+.

Enumerate every attachment history through n=9 for the initial triangle
with fixed birth order. Every unlabelled two-tree occurs, often repeatedly.
Integer radical enclosures certify strict comparisons. Neither the checks
nor a classification database are needed for the mathematical proofs.
"""
from collections import Counter
from itertools import combinations
from math import isqrt


def paths(n, k=2):
    return tuple((i, j) for j in range(n) for i in range(max(0, j-k), j))


def all_histories(n):
    if n == 3:
        yield paths(n)
        return
    for edges in all_histories(n-1):
        for i, j in edges:
            yield edges + ((i, n-1), (j, n-1))


def indices(n, edges):
    d = [0]*n
    for i, j in edges:
        d[i] += 1
        d[j] += 1
    index = Counter(d[i]**2 + d[j]**2 for i, j in edges)
    freq = Counter(d)
    coindex = Counter()
    for i, j in combinations(freq, 2):
        coindex[i*i+j*j] += freq[i]*freq[j]
    for i, mult in freq.items():
        coindex[2*i*i] += mult*(mult-1)//2
    coindex -= index
    return index, coindex


def enclose(terms):
    # Return endpoints in units of 10^-9.
    lower = sum(mult*isqrt(rad*10**18) for rad, mult in terms.items())
    return lower, lower + sum(terms.values())


def square_of_path(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    start = next(i for i in range(n) if len(adj[i]) == 2)
    path = [start, min(adj[start], key=lambda i: len(adj[i]))]
    while len(path) < n:
        candidates = (adj[path[-1]] & adj[path[-2]]) - set(path)
        if len(candidates) != 1:
            return False
        path.append(candidates.pop())
    return all(path[i] in adj[path[j]] for i, j in paths(n))


def small():
    for n in range(6, 10):
        ref, refco = indices(n, paths(n))
        assert ref == Counter({13: 2, 20: 2, 25: 4, 32: 2*n-11})
        _, bound = enclose(ref)
        _, cobound = enclose(refco)
        total = hits = better = 0
        for edges in all_histories(n):
            total += 1
            so, co = indices(n, edges)
            if so == ref:
                hits += 1
                assert square_of_path(n, edges)
            else:
                assert enclose(so)[0] > bound
            if enclose(co)[0] > cobound:
                better += 1
        assert hits > 0
        print(f"n={n}, histories={total}, index ties={hits}, "
              f"strict coindex improvements={better}")


def explicit():
    for t in (20, 30, 40, 70, 100):
        h = 2*t
        n = t*t+h
        added = tuple((2*((j-h)//t)+offset, j)
                      for j in range(h, n) for offset in (0, 1))
        _, co = indices(n, paths(h) + added)
        _, ref = indices(n, paths(n))
        lower = enclose(co)[0]
        upper = enclose(ref)[1]
        assert lower > upper
        print(f"t={t}, n={n}, coindex improvement exceeds "
              f"{(lower-upper)//10**9}")



def one_vertex():
    # Compare squared radical arguments in the two nonedge sums.
    for n in [19, 20, 21, 24, 30, 60, 100, 250]:
        co = indices(n, paths(n-1) + ((1, n-1), (3, n-1)))[1]
        ref = indices(n, paths(n))[1]
        assert co-ref == Counter({8: 2, 20: n-9, 29: 2, 34: 1, 41: n-9})
        assert ref-co == Counter({18: 1, 25: n-5, 32: n-9})
        assert enclose(co)[0] - enclose(ref)[1] > 190_000_000
    print("One-vertex modification: 8 count and radical checks passed.")


def critical_interval():
    from fractions import Fraction as Q
    for i, j, k, a, b in [(588, 125, 713, 20367285, 89767766),
                           (588, 125, 714, 20502007, 89789115),
                           (941, 200, 713, 20360396, 89768733)]:
        x = Q(k,1000)
        r0, r1 = Q(a,10**8), Q(a+1,10**8)
        u0, u1 = Q(b,10**8), Q(b+3,10**8)
        assert r0**j < x**i < r1**j
        assert u0**i < ((1+r0)/2)**j and ((1+r1)/2)**j < u1**i
        w = 1 + x*(x-1)/2
        if i == 588:
            assert w-u1 > Q(6,10**6)
            if k == 713:
                assert x-Q(1,2)-u0*r0/x/(1+r0) < 0
            else:
                assert x-Q(1,2)-u1*r1/x/(1+r1) > 0
        else:
            assert w-u0 < -Q(2,10**6)
    print("Critical exponent: all three rational enclosures passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    small()
    explicit()
    one_vertex()
    critical_interval()
    print("PASS")
