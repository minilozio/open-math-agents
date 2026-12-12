"""Lozio. Check prime-power certificates on the OEIS A338338 table from stdin."""
from collections import defaultdict
from math import gcd, prod
import sys


def support(v):
    assert v >= 1
    s = set()
    j = 2
    while j * j <= v:
        while v % j == 0:
            s.add(j)
            v //= j
        j += 1
    if v > 1:
        s.add(v)
    return s


def verify(values):
    used = set()
    runs = {}
    starts = defaultdict(int)
    by_prime = defaultdict(lambda: {True: (0, 0), False: (0, 0)})
    masks = [set()] + [support(v) for v in values[1:]]
    thin = 0
    thin_end = (0, 0, 0)
    twos = []
    transitions = []
    best_thin = (0, 0, 0)
    for i, v in enumerate(values[1:], 1):
        need = frozenset(p for p, r in runs.items() if r < 3)
        f = prod(p for p, r in runs.items() if r == 3)
        step = prod(need)
        x = max(step, starts[need])
        while x in used:
            x += step
        starts[need] = x
        while x in used or gcd(x, f) != 1:
            x += step
        assert x == v, (i, v, x)
        used.add(v)
        runs = {p: runs.get(p, 0) + 1 for p in masks[i]}
        if len(runs) != 1 or i == len(values)-1:
            continue
        p = next(iter(runs))
        follow = p in masks[i+1]
        bound = values[i+1] - 1
        transitions.append((bound, p, follow, i))
        by_prime[p][follow] = max((bound, i), by_prime[p][follow])
        if p == 2 and not follow:
            twos.append((i, v, sorted(masks[i-1] - {2}), values[i+1]))
        if i >= 2 and len(masks[i-1] - {p}) <= 1:
            bound = min(bound, values[i-1]-1, v-1)
            for k in range(p, bound + 1, p):
                if len(support(k)) <= 2:
                    assert k in used
            thin += 1
            if not follow:
                thin_end = max(thin_end, (bound, p, i))
            best_thin = max(best_thin, (bound, p, i))
    best = max((min(h[True][0], h[False][0]), p, h[True][1], h[False][1])
               for p, h in by_prime.items())
    B, p, n, m = best
    assert set(range(1, B+1)) <= set(values[1:max(n,m)+1])
    # Find the smallest integer compatible with all the necessary local
    # conditions from prime powers. Inspect the actual prefix only afterwards.
    def compatible(k):
        for bound, prime, continues, i in transitions:
            if k > bound:
                continue
            if (k % prime == 0) == continues:
                return False
            if not continues and k < values[i]:
                prior = masks[i-1] - {prime}
                if not any(k % q == 0 for q in prior):
                    return False
                if k < values[i-1] and len(support(k)) <= 2 and len(prior) <= 1:
                    return False
        return True

    first = next(k for k in range(1, len(values)+1) if compatible(k))
    mex = next(k for k in range(1, len(values)+1) if k not in used)
    assert first <= mex
    print("Exact greedy prefix", len(used))
    print("Least compatible value and actual least missing value", first, mex)
    print("Two-phase bound, prime, continuing index, ending index", best)
    print("Two powers and successors", values[n:n+2], values[m:m+2])
    print("Thin predecessors tested", thin)
    print("Best two-prime bound, prime, index", best_thin)
    print("Best at a run end", thin_end)
    print("Ending powers of two, other primes just before, successor", twos)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without optimization.")
    values = [0]
    for line in sys.stdin:
        if line.strip() and not line.startswith("#"):
            index, value = map(int, line.split())
            assert index == len(values)
            values.append(value)
    verify(values)
