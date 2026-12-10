"""Finite, exact guards only: no samples claimed from the Wilson ensemble."""
from fractions import Fraction as Q
from itertools import permutations, product
from random import Random
from decimal import Decimal as D, localcontext

rng=Random(125)
def parity(p):
    return (-1)**sum(i<j and p[i]>p[j] for i in range(len(p)) for j in range(len(p)))
def rotperm():
    p=rng.choice(list(permutations(range(3))))
    a,b=(rng.choice([-1,1]) for _ in range(2))
    signs=[a,b,a*b*parity(p)]
    return tuple(tuple(signs[i]*int(p[i]==j) for j in range(3)) for i in range(3))
def tr(U): return tuple(zip(*U))
def apply(U,v): return [sum(a*b for a,b in zip(row,v)) for row in U]
def nxt(k,L,n): return k%L, (-1)**(int(k//L)%2) if n else 1
def check_stencil(N,T,xb,tb):
    # Fold in the two inert spatial axes. Real adjoint proper rotations are exact
    # signed permutations, lifts exist in SU(2). Both fundamental AP seam signs on spinors.
    U={(x,t,j):rotperm() for x,t,j in product(range(N),range(T),range(2))}
    theta=2*xb+1           # x' = theta - x, fixes the chosen directed bond as a bond
    y=lambda x:(theta-x)%N
    V={(x,t,j):(tr(U[(y(x)-1)%N,t,j]) if j==0 else U[y(x),t,j])
          for x,t,j in product(range(N),range(T),range(2))}
    def refl(v):
        return {(x,t,b,c):s*v[y(x),t,b,c] for x,t,b,c in v
                for _,s in [nxt(theta-x,N,True)]}
    def shift(W,v,j,d):
        z={}
        for x,t,b in product(range(N),range(T),range(2)):
            xx,sgx=nxt(x+d if j==0 else x,N,True)
            tt,sgt=nxt(t+d if j==1 else t,T,True)
            mat=W[x,t,j] if d==1 else tr(W[xx,tt,j])
            v1=apply(mat,[v[xx,tt,b,c] for c in range(3)])
            for c in range(3): z[x,t,b,c]=sgx*sgt*v1[c]
        return z
    def scalar(v):
        return {k:a*int(k[0]==xb and k[1]==tb) for k,a in v.items()}
    def Vs(W,v):
        a=shift(W,scalar(v),0,-1); b=scalar(shift(W,v,0,1))
        return {k:a[k]-b[k] for k in a}
    def B(W,v,block): # gamma_time H†; project only this endpoint orientation
        a=shift(W,v,1,1 if block==0 else -1)
        return {k:a[k]*int(k[2]==block)*(1 if block==0 else -1) for k in a}
    f={(x,t,b,c):rng.randrange(-9,10) for x,t,b,c in
       product(range(N),range(T),range(2),range(3))}
    checked=0
    for block,left in product(range(2),range(2)):
        def mark(W,v):
            return Vs(W,B(W,v,block)) if left else B(W,Vs(W,v),block)
        a=refl(mark(U,f)); b=mark(V,refl(f))
        assert all(a[k]==-b[k] for k in a)
        assert any(z!=0 for z in a.values())
        checked+=1
    return checked
stencil=sum(check_stencil(n,t,x,y) for n,t in [(4,4),(6,4),(6,6)]
                for x,y in [(0,0),(n-1,0),(0,t-1),(n-1,t-1),(2,1)])

# Exact primitive root at N=4; positive original+shift; odd separated sign,
# possibly nonzero signed original contact, held-clock symbol not concentrated.
cp=[(1,0),(0,1),(-1,0),(0,-1)]
count=0
for it in range(200):
    # Physical signed negative two-arc profile for a positive transfer ratio.
    q=Q(rng.randint(1,5),7); a=Q(rng.randint(1,9),11)
    c=[Q(0)]+[-a*(q**n+q**(4-n)) for n in range(1,4)]
    c[0]=Q(rng.randint(0,7),5)-sum(c[1:])
    # An explicit scale on the good-law contact shift, not a generic size-one salt.
    eps=Q(1,rng.randint(3,97)); c=[eps**2*v for v in c]
    F=[sum(c[n]*cp[(k*n)%4][0] for n in range(4)) for k in range(4)]
    assert min(F)>=0 and max(F)<=2*sum(F)/4
    M=eps**2*Q(rng.randint(0,6),4)
    H=[v-M for v in F]
    m=rng.randint(1,4); S=rng.sample(range(4),m)
    assert sum(abs(H[i]) for i in S)/4 <= m*Q(1,4)*(2*sum(F)/4+M)
    count+=1
# An intentionally NON-equivariant decomposition of a real antisymmetric
# spatial source. Deleting one sign/path before projecting can break the sign.
n=12; source=[0]*n
for i in range(6): source[i]=rng.randrange(1,10); source[-i-1]=-source[i]
P=[rng.randrange(-10,11) for _ in range(n)]
E=[source[i]-P[i] for i in range(n)]
odd=lambda X:[Q(u-v,2) for u,v in zip(X,reversed(X))]
assert odd(P)!=P and odd(E)!=E
assert [a+b for a,b in zip(odd(P),odd(E))]==source
# Stationary two-orientation clock difference (asymmetric cross is deliberate).
a=[Q(i*i-3*i,7) for i in range(9)]; b=[Q((2*i+1)%5,13) for i in range(9)]
C=lambda dt:sum(a[i]*b[(i+dt)%len(b)] for i in range(len(a)))
assert C(1)!=C(-1)
assert 2*C(0)-C(1)-C(-1)==sum((a[(i+1)%9]-a[i])*(b[(i+1)%9]-b[i]) for i in range(9))
with localcontext() as ctx:
    ctx.prec=55
    d=D(5)/D(10)**6; rate=8*(D(347)/50).ln()*d+3*d*d/4
    gamma=8*rate
    assert D('.00061993')<gamma<D('.00061995')
    assert ((D(10)/7).ln()/700)>rate
    assert (1+gamma)<3
print(f'PASS: {stencil} true AP/color ordered mixed-V reflection tests; {count} exact signed clock/subset brackets; nonlinear ordering/projection guard and both unequal adjacent correlations; gamma={gamma}')
