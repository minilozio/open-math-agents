# Lozio
"""Exact rational margins for the asymptotic triangular bound."""
from fractions import Fraction as F

# The probability of no common prime is at least (6/pi^2)
# divided by the product of factors from the forbidden primes.
def tail(bound):
    prob = F(6) / F(22,7)**2
    for p in (2,3,5,7):
        if p <= bound:
            prob /= 1-F(1,p*p)
    return 1-prob


def verify(d, alpha, t, omit_through, left, right, condition):
    # The ratio (m-2+w)^2/(2*m*w) increases with m,w for
    # m <= 2, w <= 1, m+w>2. Only interval endpoints need checking.
    s = tail(omit_through)
    m1, w1 = alpha*(d-1), t*left
    m2, w2 = alpha*(d-right), t
    margin = []
    for m,w in ((m1,w1),(m2,w2)):
        assert 0 < w <= 1 and m <= 2 and m+w > 2
        margin.append((m+w-2)**2/(2*m*w)-s)
    print(f'd={d}, {condition}, [{left},{right}]: margins above upper bound', *margin)
    assert min(margin)>0

verify(6,F(1,3),F(1),3,F(5,6),F(7,5),'all')
verify(4,F(1,2),F(1),5,F(7,8),F(6,5),'15 divides u')
verify(3,F(1),F(1,2),3,F(3,4),F(15,14),'3 divides u')
verify(3,F(2,3),F(1),7,F(19,20),F(16,15),'70 divides u')
