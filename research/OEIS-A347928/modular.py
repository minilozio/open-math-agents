# Lozio
"""The section operators of certificate.py computed directly modulo p."""
from functools import lru_cache
from collections import defaultdict

@lru_cache(None)
def operator(p):
    def reduce(ex):
        return {k:v%p for k,v in ex.items() if v%p}
    def add(*xs):
        out=defaultdict(int)
        for x in xs:
            for i,c in x.items():
                out[i]+=c
        return reduce(out)
    def scale(k,x):
        return {i:k*c%p for i,c in x.items()} if k%p else {}
    def mul(a,b):
        out=defaultdict(int)
        for i,c in a.items():
            for j,d in b.items():
                m=(i[0]+j[0],*sorted(i[1:]+j[1:]))
                out[m]+=c*d
        return reduce(out)
    def pmul(u,v):
        x,y=u
        a,b=v
        return add(mul(x,a),mul({(0,):1,(1,):-1},mul(y,b))),add(mul(x,b),mul(y,a))
    @lru_cache(None)
    def layers(d):
        h=(p+1)//2
        v=[pmul(layers(i),layers(d-i)) for i in range(1,d)]
        t=(add(*(x for x,y in v)),add(*(y for x,y in v)))
        a,b=pmul(({(-1,):1,(0,):-h},{(-1,):-1}),t)
        return add({(0,d):h},a),add({(-1,):1} if d==1 else {},b)
    @lru_cache(None)
    def pairs(m):
        i,*a=m
        if a:return pmul(pairs(m[:-1]),layers(a[-1]))
        if i==0:return ({(0,):1},{})
        if i>0:return pmul(pairs((i-1,)),({(0,):1},{(0,):-1}))
        return pmul(pairs((i+1,)),({(-1,):1},{(-1,):1}))
    def section(x,b=0):
        return add(*(scale(c,pairs(i)[b]) for i,c in x.items()))
    return section
