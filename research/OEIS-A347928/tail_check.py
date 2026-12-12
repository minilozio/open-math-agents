# Lozio
"""Exact low-order translations for DENSITY_ONE.md. Run python3 -B tail_check.py.

Only Python's standard library and the accompanying certificate.py are used.
Monomial (i,j1,...,jk) represents C^(-i) U_j1 ... U_jk.
"""
from functools import lru_cache
from certificate import Q, C, add, scale, mul, sec, mod, coeff

if not __debug__:
    raise SystemExit("Run without -O so that all identities are checked.")


def key(m):
    return sum(m[1:]), tuple(sorted(m[1:], reverse=True)), -m[0]


@lru_cache(None)
def inverse(m, bit):
    """Solve for the preimage of one monomial by triangular elimination."""
    assert m[0] < 0
    row = sec({m: 1}, bit)
    diag = row.pop(m)
    assert diag == Q(2)**(-m[0]-len(m))
    assert all(v[0] < 0 and key(v) < key(m) for v in row)
    y = add({m: 1}, *(scale(-c, inverse(v, bit)) for v, c in row.items()))
    y = scale(Q(1)/diag, y)
    assert sec(y, bit) == {m: 1}
    return y


def act(row, word):
    for letter in word:
        assert letter in 'AZaz'
        bit = int(letter.upper() == 'Z')
        if letter.isupper():
            row = sec(row, bit)
        else:
            row = add(*(scale(c, inverse(m, bit)) for m, c in row.items()))
    return row


def inv(word):
    return word[::-1].swapcase()


H = 'Az'
g = H + 'A' + inv(H) + 'z'
T = 'Z' + g + g + 'z' + inv(g)


def delta(row, word=T):
    return add(act(row, word), scale(-1, row))


def power(alpha, depth):
    # Coefficients of C Y^alpha from Y (Y^alpha)' = alpha Y' Y^alpha.
    rows = [C]
    for i in range(1, depth+1):
        rows.append(add(*(scale(Q((alpha+1)*j-i, i), mul(rows[i-j], {(0,j): 1}))
                          for j in range(1, i+1))))
    return rows


def translations():
    assert delta(C) == delta({(-1,1): 1}) == {}
    assert delta({(-1,1): 1}, g) == scale(Q(-1,2), C)
    assert delta({(-1,2): 1}) == {(-3,): Q(-5,32)}
    assert delta({(-1,1,1): 1}) == {(-2,): Q(-5,32)}
    for a in range(5):
        d = [mod(delta(r), 5) for r in power(a, 3)]
        assert d[:3] == [{}, {}, {}]
        assert d[3] == mod({(-3,): 4*a, (-2,): 2*a*(a-1)}, 5)
    print("Rational identities through degree two and mod 5 through degree three passed.")


def small_table():
    # M = sign mod 9. In each column z, j represents z-d-1 mod 9.
    for d, expected in [(1,'002402042'), (4,'002402042'), (7,'442042402'), (3,'442042402')]:
        alpha = (2*d-1) % 9
        layers = [mod(delta(row), 3) for row in power(alpha, 4)]
        assert all(len(m) == 1 and -9 <= m[0] <= -2 for y in layers for m in y)
        entries = []
        for z in range(9):
            j = (z-d-1) % 9
            entries.append(next((i for i, y in enumerate(layers) if coeff(y, j) % 3), 0))
        assert ''.join(map(str, entries)) == expected
        print("d mod 9 =", d, "   first nonzero degrees", expected)
    for B, choices in [(1,(1,7)), (4,(1,3)), (7,(7,1))]:
        first, second = (B*u % 9 for u in choices)
        assert first in (1,4) and second in (7,3)


if __name__ == '__main__':
    translations()
    small_table()
