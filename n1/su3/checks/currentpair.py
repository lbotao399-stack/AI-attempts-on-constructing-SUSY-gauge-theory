"""Independent finite tests of the mixed contact and ordered operations."""
from itertools import combinations, permutations, product
from functools import lru_cache
from math import factorial
import numpy as np
from low import G, C, t, axes, close, eye

for a,b in product(range(2),repeat=2):
    v=t[:,a,b]
    for X in eye(16).reshape(16,4,4):
        # X[nu,i] is d_nu R_i
        c1=X.T-np.trace(X)*eye(4)
        minus_div=np.array([sum(v[n]*X[n,m]-v[m]*X[n,n] for n in axes)
                            for m in axes])
        close(minus_div,c1@v)
        for r in eye(4):
            K=np.outer(v,r)-np.outer(r,v)
            close(K+K.T,0)

for m,(i,j) in product(axes,combinations(axes,2)):
    w=G[i]@G[j]@G[m]@np.linalg.inv(C)
    for two in (w[:2,2:],w[2:,:2]):
        close(two.conj().T@two,eye(2))
    # Independent use of the antisymmetrized sum in the stencil.
    F=np.zeros((4,4),int)
    F[i,j]=1
    F[j,i]=-1
    alt=sum(G[k]@G[l]*F[k,l] for k,l in product(axes,repeat=2))/2
    mix=sum(F[m,l]*G[l] for l in axes)
    close(alt@G[m],G[i]@G[j]@G[m])
    close(mix,(m==i)*G[j]-(m==j)*G[i])
# Mixed triple insertion on all sublists of a shuffled source.
word=('E0','J0','H0','E1','B','J1','H1','J2','E2','H2')
def odd(x):
    return not x.startswith('H')
def sign(w):
    a=[word.index(x) for x in w if odd(x)]
    return (-1)**sum(i>j for i,j in combinations(a,2))
def triples(w):
    return product(*[[x for x in w if x.startswith(y)] for y in 'HJE'])
def base(w):
    return 1+sum((2+i)**3 for i,x in enumerate(word) if x in w)
def apply(w,p):
    ans=0
    for i,j,k in triples(w):
        rest=tuple(x for x in w if x not in (i,j,k))
        weight=13+int(i[1])+7*int(j[1])-11*int(k[1])
        ans+=sign((i,j,k)+rest)*weight*p(rest)
    return ans
def expo(w,p,z):
    v=p(w)
    fn=p
    for k in range(1,4):
        fn=lambda u,f=fn:apply(u,f)
        a=fn(w)
        assert a%factorial(k)==0
        v+=z**k*(a//factorial(k))
    return v
@lru_cache(None)
def plus(w):
    return expo(w,base,1)
for flags in product((0,1),repeat=len(word)):
    w=tuple(x for x,b in zip(word,flags) if b)
    assert expo(w,plus,-1)==base(w)
assert plus(word)!=base(word)
# Each marked L multiplies by one Fourier character.
# A divergence-free velocity D shifts by h, with symbol det(h,k).
vel=[(0,1),(1,0),(2,-1),(1,2),(-2,1)]
waves=[(1,1),(-1,2),(0,1),(-1,-1),(3,2)]
def add(a,b):
    return a[0]+b[0],a[1]+b[1]
def det(i,k):
    a,b=vel[i]
    return a*k[1]-b*k[0]
def summ(seq):
    x=(0,0)
    for k in seq:
        x=add(x,k)
    return x
@lru_cache(None)
def rhs(A,v,k):
    if not A:
        return int(add(v,k)==(0,0))
    j=A[0]
    B=A[1:]
    y=rhs(B,v,add(k,waves[j]))-det(j,k)*rhs(B,v,add(k,vel[j]))
    y-=det(j,v)*rhs(B,add(v,vel[j]),k)
    for t0,i in enumerate(B):
        y-=det(j,waves[i])*rhs(B[:t0]+B[t0+1:],add(add(v,vel[j]),waves[i]),k)
    return y
for v in [(2,3),(0,0)]:
    k0=summ([v]+waves)
    for diff in [(0,0),(2,0),(-2,-1),(1,2)]:
        k=add((-k0[0],-k0[1]),diff)
        for order in permutations(range(5)):
            assert rhs(order,v,k)==int(diff==(0,0))
        rhs.cache_clear()
print('64 divergence tensors, 48 Clifford blocks, 1024 restrictions, 960 ordered transposes')
