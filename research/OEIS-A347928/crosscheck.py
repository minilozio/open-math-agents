# Lozio
"""Supplementary direct check against the defining recurrence. No role in the proofs."""
from certificate import initial,mod,sec,project,valuation


def verify(p,limit=360):
    h=pow(2,-1,p)
    N=[[0],[-1,1]+[0]*5]
    for n in range(2,limit+1):
        a=[0]*7
        # Work with N_n(-1+L) modulo L^7. The quadratic convolution uses symmetry.
        if n%2==0:
            a=N[n//2].copy()
        for i in range(1,n//2+1):
            b,c=N[i],N[n-i]
            mult=1 if i*2==n else 2
            for j in range(7):
                a[j]+=mult*sum(b[k]*c[j-k] for k in range(j+1))
        a=[x*h%p for x in a]
        N.append(a)
        e=n%2
        K=valuation(n-e,2)
        assert a[1]==(-1)**e*(pow(2,-K,p)-1)%p
        if pow(2,K,p)!=1:
            continue
        if p not in [3,7,31]:
            assert a[3]==(-1)**(e+1)*5*pow(84,-1,p)*K*n*(n-1)%p
        if p==7:
            assert a[2]==(-1)**e*6*(K//3)*n*(n-1)%p
        if p==31:
            assert a[3]==(-1)**e*11*K*n*(n-1)*(n-8)*(n-24)%p
        if p==5:
            assert a[5]==(-1)**e*2*(K//4)*int(n%5 in [0,1,3])%p
        if p==3 and K%6!=0:
            assert a[3]==(-1)**(e+1)*(K//2)%p
        if p==3 and K%6==0:
            assert a[4]==(-1)**e*(K//6)*int(n%3==2)%p
            assert a[5]==(-1)**(e+1)*(K//6)*int(n%9 in [4,5,6])%p
        d={3:6,5:6,7:3}.get(p,4)
        V=initial(d,e)
        for _ in range(K-1):
            V=mod(sec(V),p)
        V=mod(project(V),p)
        t=(n-e)>>(K+1)
        while t:
            V=mod(sec(V,t%2),p)
            t//=2
        assert a[d]==sum(c for i,c in V.items() if len(i)==1)%p


if __name__=='__main__':
    for p in (3,5,7,17,31,127):
        verify(p)
    print('Direct Taylor recurrence agrees up to n=360 for six primes.')
