# Lozio
"""Exact certificate for the odd-content bounds in README.md, Python 3.9+.

No floating-point arithmetic, stored data files, network access or packages.
Monomials (i,d1,...,dk) encode W^i U_d1 ... U_dk, with W = 1-w.
All identities are checked before specialization to actual formal power series.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import comb

if not __debug__:
    raise SystemExit("Run without -O so that the certificate is checked.")

one = {(0,): 1}
zero = {}
C = {(-1,): 1}
w = {(0,): 1, (1,): -1}
half = Q(1, 2)


def add(*xs):
    out = defaultdict(int)
    for x in xs:
        for i, c in x.items():
            out[i] += c
    return {i: c for i, c in out.items() if c}


def scale(k, a):
    return {i: k*c for i, c in a.items()} if k else zero


def mul(a, b):
    out = defaultdict(int)
    for i, c in a.items():
        for j, d in b.items():
            m = (i[0]+j[0], *sorted(i[1:]+j[1:]))
            out[m] += c*d
    return {i: c for i, c in out.items() if c}


def pair_mul(a, b):
    x, y = a
    u, v = b
    return (add(mul(x,u), mul(w,mul(y,v))), add(mul(x,v), mul(y,u)))


def pair_add(*xs):
    return tuple(add(*a) for a in zip(*xs)) if xs else (zero, zero)


@lru_cache(None)
def layer(d):
    # 2U = U(w^2) + 2 L w/(1-w^2) + ((1-w)/(1+w)) U^2.
    ratio = (add(scale(2,C), scale(-1,one)), scale(-2,C))
    prod = pair_add(*(pair_mul(layer(i), layer(d-i)) for i in range(1,d)))
    return pair_add(({(0,d): half}, C if d==1 else zero),
                    pair_mul(ratio, tuple(scale(half,y) for y in prod)))


@lru_cache(None)
def pair(m):
    i, *a = m
    if a:
        return pair_mul(pair(m[:-1]), layer(a[-1]))
    if i == 0:
        return (one, zero)
    if i > 0:
        return pair_mul(pair((i-1,)), (one,scale(-1,one)))
    return pair_mul(pair((i+1,)), (C,C))


def sec(p, bit=0):
    return add(*(scale(c,pair(i)[bit]) for i,c in p.items()))


def project(p):
    return sec(p,1)


def initial(d, e):
    return sec({(1,d):1},e)


def mod(p, m):
    out = {i: c.numerator*pow(c.denominator,-1,m)%m for i,c in p.items()}
    return {i:c for i,c in out.items() if c}


def powers(p, count):
    for _ in range(count):
        yield p
        p = sec(p)


# Eigenvalues 2^j and exponents of factors in a verified annihilator.
mult = {
    1: (1,1),
    2: (1,1,1,1,1),
    3: (1,1,1,1,2,2,1,1),
    4: (1,1,1,1,2,3,3,2,2,1,1),
    5: (1,1,1,1,2,3,4,4,3,3,2,2,1,1),
}


def modes(d):
    return [(Q(2)**j,i) for j,m in enumerate(mult[d],-d) for i in range(m)]


def check_annihilator(p, d):
    for u,_ in modes(d):
        p = add(sec(p), scale(-u,p))
    assert not p


def decomposition(d,e):
    # Solve for vectors B[u,i] in sum u^K K^i B[u,i] by exact elimination.
    basis = modes(d)
    m = len(basis)
    mat = [[u**k*k**i for u,i in basis] for k in range(1,m+1)]
    vec = list(powers(initial(d,e),m))
    for j in range(m):
        pivot = next(r for r in range(j,m) if mat[r][j])
        mat[j],mat[pivot] = mat[pivot],mat[j]
        vec[j],vec[pivot] = vec[pivot],vec[j]
        v = mat[j][j]
        mat[j] = [t/v for t in mat[j]]
        vec[j] = scale(1/v,vec[j])
        for r in range(m):
            if r != j and mat[r][j]:
                c = mat[r][j]
                mat[r] = [x-c*y for x,y in zip(mat[r],mat[j])]
                vec[r] = add(vec[r],scale(-c,vec[j]))
    B = dict(zip(basis,vec))
    # These identities, rather than the interpolation alone, certify every K.
    assert add(*(scale(u,b) for (u,i),b in B.items())) == initial(d,e)
    for (u,i),b in B.items():
        assert sec(b) == add(*(scale(u*comb(k,i),x) for (v,k),x in B.items()
                               if u==v and k>=i))
    return {t:project(b) for t,b in B.items()}


def check_first_and_third(e):
    linear = decomposition(1,e)
    assert linear[(half,0)] == scale((-1)**e,C)
    assert linear[(1,0)] == scale((-1)**(e+1),C)
    cubic = decomposition(3,e)
    assert all(109368 % c.denominator == 0 for b in cubic.values() for c in b.values())
    assert not add(*(b for (_,i),b in cubic.items() if i==0))
    total = add(*(b for (_,i),b in cubic.items() if i==1))
    # [w^a] target is (2a+1+e)(2a+e).
    target = {(-3,):8, (-2,):-10+4*e}
    if not e:
        target[(-1,)] = 2
    assert total == scale(Q((-1)**(e+1)*5,84),target)


def valuation(k,p):
    assert k>0
    v=0
    while k%p==0:
        v+=1
        k//=p
    return v


def differences(d,e,h,p):
    # F(r) = project(T^(h*r-1) initial) for r>=1.
    # Check its extension at r=0 equals 0 using the inverse of T.
    v = initial(d,e)
    poly = [Q(1)]
    for u,_ in modes(d):
        poly = [a-u*b for a,b in zip([0]+poly,poly+[0])]
    degree = len(poly)-1
    assert degree <= 29
    inverse = add(*(scale(-b/poly[0],x) for b,x in zip(poly[1:],powers(v,degree))))
    assert sec(inverse)==v and project(inverse)==zero
    vals = [zero]
    # Mod p^4 suffices as v_p(k) <= 3 through k=39 for p>=3.
    m = p**4
    for i in range(1,39*h+1):
        if i%h==0:
            vals.append(mod(project(v),m))
        v = mod(sec(v),m)
    residues = {}
    for k in range(1,40):
        vals = [mod(add(x,scale(-1,y)),m) for x,y in zip(vals[1:],vals)]
        pk = p**valuation(k,p)
        assert not mod(vals[0],pk)
        z = mod(scale(Q(1,pk),vals[0]),p)
        if z:
            residues[k] = z
    return residues


def coeff(x,a):
    assert all(len(i)==1 and i[0]<0 for i in x)
    return sum(c*comb(a-i[0]-1,-i[0]-1) for i,c in x.items())


def check_small_primes(e):
    for p,h,d,period in [(3,2,3,3),(3,6,4,9),(3,6,5,9),(5,4,5,5),
                          (7,3,2,7),(31,5,3,31)]:
        assert pow(2,h,period)==1
        z = differences(d,e,h,p)
        assert set(z) == ({1,3} if (p,h)==(3,2) else {1})
        assert all(len(i)==1 and -period<=i[0]<0 for b in z.values() for i in b)
        for a in range(period):
            n = 2*a+1+e
            sign = (-1)**e
            c = coeff(z[1],a)
            if (p,h)==(3,2):
                assert (c+sign)%3==0
                assert (c+coeff(z[3],a))%3!=0
            elif (p,d)==(3,4):
                assert (c-sign*int(n%3==2))%3==0
            elif (p,d)==(3,5):
                assert (c+sign*int(n%9 in (4,5,6)))%3==0
            elif p==5:
                assert (c-2*sign*int(n%5 in (0,1,3)))%5==0
            elif p==7:
                assert (c-6*sign*n*(n-1))%7==0
            elif p==31:
                assert (c-55*sign*n*(n-1)*(n-8)*(n-24))%31==0


if __name__ == '__main__':
    for e in (0,1):
        for d in mult:
            check_annihilator(initial(d,e),d)
        check_first_and_third(e)
        check_small_primes(e)
        print(f'Parity {e} passed the symbolic identities and finite differences.')
