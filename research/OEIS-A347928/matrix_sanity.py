# Lozio
"""Optional cross-check of the state matrices against direct coefficient calculations."""
from functools import lru_cache
import numpy as np
from group_check import depths,system


@lru_cache(None)
def direct(p,D=13,N=512):
    # The independent recurrence for N_n(t), truncated after substituting t=-1+L.
    h=pow(2,-1,p)
    a=np.zeros((N,D+1),dtype=np.int64)
    a[1,0]=-1
    a[1,1]=1
    assert (D+1)*N*p*p < 2**63
    for n in range(2,N):
        # Sum over the index first, then collect equal Taylor degrees.
        products=a[1:n].T@a[n-1:0:-1]
        for j in range(D+1):
            t=sum(int(products[i,j-i]) for i in range(j+1))
            if n%2==0:t+=int(a[n//2,j])
            a[n,j]=t*h%p
    return a


def verify(p,K,B):
    d={3:6,5:6,7:3}.get(p,4)
    S,maps,outputs=system(p,K,d,B)
    n=128
    coeffs=direct(p)
    # From W U = 1+w-G, coefficients of U_d are cumulative sums of A_d.
    u=np.cumsum(coeffs[:n],axis=0)%p
    @lru_cache(None)
    def monomial(z):
        i,*a=z
        if a:
            return np.convolve(monomial(z[:-1]),u[:,a[-1]])[:n]%p
        if i<0:
            return np.cumsum(monomial((i+1,)))%p
        assert i==0
        return np.array([1]+[0]*(n-1),dtype=np.int64)
    states=np.stack([monomial(z) for z in S])
    for bit,M in enumerate(maps):
        assert np.array_equal((M@states[:,:n//2])%p,states[:,bit::2])
    for e in [0,1]:
        out=(outputs[e]@states)%p
        for a in range(n):
            i=(2*a+1)*2**K+e
            if i>=len(coeffs):break
            assert np.array_equal(out[:,a],coeffs[i,d:d+B])


if __name__=='__main__':
    count=0
    for K,r in depths.items():
        for p,b in r.items():
            if b:
                verify(p,K,b)
                count+=1
    print(f'Both digits for {count} matrix pairs agree with direct series through index 127.')
