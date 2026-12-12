# Lozio
"""Finite group certificates for successive conditional Taylor witnesses.

Run with Python 3 and NumPy. All matrix products are exact int64 operations,
with entry and dimension bounds verified before any matrix multiplication.
"""
import numpy as np
from math import comb
from fractions import Fraction
from modular import operator

if not __debug__:
    raise SystemExit("Run without -O so that the certificate is checked.")


def exceptions(q):
    return {3:(0,1,3,7),5:(2,4),31:(0,1,8,24)}.get(q,(0,1))


def system(q,k,d,B):
    sec=operator(q)
    P=[]
    for e in [0,1]:
        a=[]
        for i in range(d,d+B):
            v=sec({(1,i):1},e)
            for _ in range(k-1):
                v=sec(v)
            a.append(sec(v,1))
        P.append(a)
    S=set().union(*(row for pp in P for row in pp))
    S.add((-2,))
    if q==3:
        S.update((-j,) for j in range(1,10))
    while True:
        T=S.union(*(set(sec({i:1},b)) for i in S for b in [0,1]))
        if S==T:break
        S=T
    basis=sorted(S,key=lambda i:(sum(i[1:]),i[1:],-i[0]))
    def row(expr):
        return [expr.get(z,0) for z in basis]
    maps = np.array([[row(sec({z:1},b)) for z in basis] for b in [0,1]],dtype=np.int64)
    targets=np.array([[row(y) for y in pp] for pp in P],dtype=np.int64)
    return basis,maps,targets


def powm(m,e,q):
    r=np.eye(len(m),dtype=m.dtype)
    while e:
        if e%2:r=r@m%q
        m=m@m%q
        e//=2
    return r


def words(q,k,B):
    if q==3:
        return (['011','011111','100' if k==6 else '01102','0'+'1'*8,
                  '0'+'1'*11,'020012'+'1'*9,'0'+'1'*14,'0'+'1'*15][:B],
                ['02','01111','0201','020111','0'+'1'*11,'0'+'1'*13,
                 '0'+'1'*15,'0'+'1'*16][:B])
    if q==5:
        return (['02','0100' if k==12 else '020','011' if k==4 else '101','01111','011011','011111'][:B],
                ['010','0100' if k==16 else '02','101' if k==4 else '011',
                 '011011' if k==16 else '02011','011111','0111111'][:B])
    w=['0'+'1'*(i+1) for i in range(B)]
    if q==31 and B>=3:
        z=w.copy()
        z[2]='0211'
        return z,w
    return w,w


def prefilter(q,k):
    # Independent finite verification of the congruence filters used here.
    sec=operator(q)
    m=9 if q==3 else q
    d={3:6,5:6,7:3}.get(q,4)
    for e in [0,1]:
        rows=[]
        for i in range(1,d):
            v=sec({(1,i):1},e)
            for _ in range(k-1):
                v=sec(v)
            y=sec(v,1)
            assert all(len(z)==1 and -m<=z[0]<0 for z in y)
            if y:
                rows.append([(-z[0],c) for z,c in y.items()])
        for a in range(m):
            n=(2**k*(2*a+1)+e)%m
            if n not in exceptions(q):
                assert any(sum(c*comb(a+j-1,j-1) for j,c in row)%q for row in rows)


def check(q,k,B):
    d={3:6,5:6,7:3}.get(q,4)
    S,M,P=system(q,k,d,B)
    N=len(S)
    assert q*q*N < 2**63 and np.all(M>=0) and np.all(M<q)
    assert np.all(P>=0) and np.all(P<q)
    assert all(z[0]<0 for z in S)
    assert np.all(np.triu(M,1)==0)
    assert np.all(np.diagonal(M,axis1=1,axis2=2)!=0)
    I=np.eye(N,dtype=np.int64)
    E=q-1
    while E<(q-1)*N:E*=q
    A,Z=list(M)
    X,Y=[powm(m,E-1,q) for m in (A,Z)]
    assert np.array_equal(A@X%q,I) and np.array_equal(Z@Y%q,I)
    generators=[Z@X%q,powm(A,q-1,q),A@Z%q@X%q@Y%q]
    inv=[powm(g,E-1,q) for g in generators]
    assert all(np.array_equal(g@v%q,I) for g,v in zip(generators,inv))
    pairs={}
    def pair(name):
        if name in pairs:return pairs[name]
        i=int(name[-1])
        x,y=generators[i],inv[i]
        if len(name)==1:return x,y
        g,r=pair(name[:-1])
        h=x@g%q@y%q@r%q,g@x%q@r%q@y%q
        pairs[name]=h
        return h
    m=9 if q==3 else q
    fixed=[S.index((-i,)) for i in (range(1,10) if q==3 else [1,2])]
    for e,names in enumerate(words(q,k,B)):
        assert len(names)==B
        for j,name in enumerate(names):
            g,_=pair(name)
            assert not np.any((g-I)[fixed]),(q,k,e,j,name,'residue')
            D=P[e,:j+1]@(g-I)%q
            assert not np.any(D[:j]),(q,k,e,j,name,'lower')
            last=[(S[i],int(D[j,i])) for i in np.flatnonzero(D[j])]
            assert all(len(z)==1 and -m<=z[0] for z,c in last),(q,k,e,j,name,'layer',last)
            for n in exceptions(q):
                a=((n-e)*pow(2**k,-1,m)-1)*pow(2,-1,m)%m
                assert sum(c*comb(a-z[0]-1,-z[0]-1) for z,c in last)%q,(q,k,e,j,name,'zero',last,n)
    print('K',k,'p',q,'layers',B,'dimension',N,flush=True)

# Number of extra translated coefficients for every prime left in each class.
depths={
    3:{7:7},
    4:{5:6},
    5:{31:4},
    6:{3:8,7:6},
    7:{127:3},
    8:{5:6,17:3},
    9:{7:5,73:3},
    10:{11:3,31:3},
    11:{23:3,89:3},
    12:{3:6,5:5,7:4,13:3},
    13:{8191:0},
    14:{43:2,127:2},
    15:{7:4,31:3,151:0},
    16:{5:4,17:3,257:0},
    17:{131071:0},
    19:{524287:0},
}


def density():
    t=Fraction(3,4)
    for k in depths:
        n=2**k-1
        factors=[]
        for i in range(2,n+1):
            if n%i==0:
                factors.append(i)
                while n%i==0:n//=i
        assert n==1
        if k%6:
            factors=[p for p in factors if p!=3]
        assert set(factors)==set(depths[k])
        u=Fraction(1)
        for q,b in depths[k].items():
            assert k%q!=0 or q==3
            u-=Fraction(len(exceptions(q)),(9 if q==3 else q)*q**b)
        t+=u/2**k
    print(t,float(t))
    return t


if __name__=='__main__':
    for k,r in depths.items():
        for q,b in r.items():
            prefilter(q,k)
            if b:check(q,k,b)
    print('Lower density bound')
    assert density()>Fraction(99999,100000)
