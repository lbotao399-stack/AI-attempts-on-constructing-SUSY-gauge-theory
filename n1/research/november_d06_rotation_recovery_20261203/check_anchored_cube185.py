"""Exact ordered and antisymmetrized actual R179 transports (R185)."""
from fractions import Fraction as Q
from itertools import permutations, combinations, product
from functools import lru_cache
from random import Random

I=(1,0,0,0); Z=(0,0,0,0)
target=((0,0,0),1,2)
axes=((0,1,0,0),(0,0,1,0),(0,0,0,1))
N=4
def hm(a,b):
    p,x,y,z=a; q,u,v,w=b
    return (p*q-x*u-y*v-z*w,p*u+q*x+y*w-z*v,
            p*v+q*y+z*u-x*w,p*w+q*z+x*v-y*u)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sc(s,a):return tuple(s*x for x in a)
def neg(a):return sc(-1,a)
def sub(a,b):return add(a,neg(b))
def bar(a):return (a[0],-a[1],-a[2],-a[3])
def br(a,b):return sub(hm(a,b),hm(b,a))
def vs(xs):
    a=Z
    for x in xs:a=add(a,x)
    return a
def chart(i,t):
    return add(sc((1-t*t)/(1+t*t),I),sc(2*t/(1+t*t),axes[i]))
def st(x,j,s=1):
    return tuple((a+s*(i==j))%N for i,a in enumerate(x))
def sw(x):return (x[0],x[2],x[1])
def sj(j):return (0,2,1)[j]
def perm_sign(p):return (-1)**sum(p[i]>p[j] for i,j in combinations(range(len(p)),2))

def fields(U):
    def path(x,es):
        q=I
        for j,s in es:
            if s==-1:x=st(x,j,-1)
            q=hm(q,U(x,j) if s==1 else bar(U(x,j)))
            if s==1:x=st(x,j)
        return q
    def T(x,j,s,g):
        y=st(x,j,s); q=U(x,j) if s==1 else bar(U(y,j))
        return hm(hm(q,g(y)),bar(q))
    @lru_cache(None)
    def B(x,i,j):
        q=path(x,((i,1),(j,1),(i,-1),(j,-1)))
        return sc(Q(1,8),sub(q,bar(q)))
    def triple(x,i,j,k):
        return (B(x,i,j),T(x,j,1,lambda v:B(v,i,k)),B(x,j,k)),(
            T(x,i,1,lambda v:B(v,j,k)),B(x,i,k),T(x,k,1,lambda v:B(v,i,j)))
    @lru_cache(None)
    def Eraw(x,i,j,k):
        a,b=triple(x,i,j,k)
        return sc(2,vs(sub(br(a[r],a[s]),br(b[r],b[s])) for r,s in combinations(range(3),2)))
    def E(x,i,j,k,sym=False):
        p=(i,j,k)
        if sym:
            return sc(Q(perm_sign(p),6),vs(sc(perm_sign(q),Eraw(x,*q)) for q in permutations(p)))
        q=tuple(sorted(p))
        return sc(perm_sign(p),Eraw(x,*q))
    def C(x,p,q):
        return vs(sc(4*sg,br(T(x,i,-1,lambda y:B(y,i,j)),
                                 T(x,i,-1,lambda y:T(y,j,1,lambda w:B(w,i,k)))))
                  for j,k,sg in ((p,q,1),(q,p,-1)) for i in range(3) if i!=j)
    def W(x,p,q,sym=False):
        d=vs(sub(T(x,i,-1,lambda v:E(v,i,p,q,sym)),E(x,i,p,q,sym))
             for i in range(3) if i not in (p,q))
        return sub(d,C(x,p,q))
    return triple,Eraw,E,C,W

def checks():
    o=(0,0,0)
    def fixture(x,j):
        return chart(j,Q(1,2)) if x==o else I
    def swapped(U):
        return lambda x,j:U(sw(x),sj(j))
    tr,raw,E,C,W=fields(fixture)
    _,sr,_,Cs,Ws=fields(swapped(fixture))
    for x,orig,other in ((o,(1344,1600,-192),(192,-1344,-1600)),
                         (st(o,0,-1),(-960,-1280,0),(960,0,-1280))):
        assert sc(10000,raw(x,0,1,2))==(0,*orig)
        assert sc(10000,raw(x,0,2,1))==(0,*other)
        assert sr(sw(x),0,1,2)==raw(x,0,2,1)
    assert sc(10000,sub(Ws(o,2,1),W(o,1,2)))==(0,1536,1536,-512)
    assert C(o,1,2)==Cs(o,2,1)
    rng=Random(185)
    ndef=nsym=0
    for _ in range(4):
        coords=list(product(range(N),repeat=3))
        data={(x,j):chart(rng.randrange(3),Q(rng.randrange(-5,6),7))
              for x in coords for j in range(3)}
        tr,raw,E,C,W=fields(lambda x,j:data[x,j])
        _,_,_,Cs,Ws=fields(swapped(lambda x,j:data[x,j]))
        for x in coords:
            for i,j,k in permutations(range(3)):
                (a,b,c),(d,e,f)=tr(x,i,j,k)
                e0=sub(vs((d,e,f)),vs((a,b,c)))
                assert add(raw(x,j,i,k),raw(x,i,j,k))==sc(-2,br(sub(a,f),e0))
                assert add(raw(x,i,k,j),raw(x,i,j,k))==sc(-2,br(sub(d,c),e0))
                ndef+=2
            for p,q in combinations(range(3),2):
                assert C(x,p,q)==Cs(sw(x),sj(p),sj(q))
                assert W(x,p,q,True)==Ws(sw(x),sj(p),sj(q),True)
                nsym+=2
    print(f"PASS: {ndef} exact oriented cube-defect and {nsym} equivariance assertions; exact raw nonzero W witness uses both transported endpoints.")

if __name__=="__main__":checks()
