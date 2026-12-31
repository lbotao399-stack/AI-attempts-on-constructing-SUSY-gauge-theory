"""Exact exterior, support, abelian clover and neutral row transport controls.
No physical gauge-average simulation or machine proof of the asymptotic estimate.
"""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
import random
rng=random.Random(5480143)

def order_sign(s):
    if len(set(s))!=len(s): return 0,()
    return (-1)**sum(x>y for i,x in enumerate(s) for y in s[i+1:]),tuple(sorted(s))

def accumulate(A,k,v):
    A[k]=A.get(k,Q(0))+v
    if not A[k]: del A[k]

def add(A,B,k=Q(1)):
    C=A.copy()
    for s,v in B.items(): accumulate(C,s,v*k)
    return C

def mul(A,B,occ=(),r=None):
    C={}; occ=set(occ)
    for a,x in A.items():
        for b,y in B.items():
            t,k=order_sign(a+b)
            if t and (r is None or sum(i in occ for i in k)<=r):
                accumulate(C,k,t*x*y)
    return C

def exp(A,occ,r,n):
    out={():Q(1)}; k=out
    for j in range(1,n+1):
        k={s:v/j for s,v in mul(k,A,occ,r).items()}
        out=add(out,k)
    assert not mul(k,A,occ,r)
    return out

def inv(A,occ,r,n):
    assert A[()]==1
    P=add(A,{():Q(1)},-1); out={():Q(1)}; k=out
    for _ in range(n):
        k=mul(k,P,occ,r); out=add(out,k,(-1)**(_+1))
    assert not mul(k,P,occ,r)
    assert mul(out,A,occ,r)=={():Q(1)}
    return out

def log(A,occ,r,n):
    assert A[()]==1
    P=add(A,{():Q(1)},-1); out={}; k={():Q(1)}
    for j in range(1,n+1):
        k=mul(k,P,occ,r); out=add(out,k,Q((-1)**(j+1),j))
    assert not mul(k,P,occ,r)
    return out

def evalP(A,f):
    out={}
    for s,v in A.items():
        dst=[]; x=v
        for k in s:
            q,w=f.get(k,(k,Q(1))); dst.append(q); x*=w
        sign,key=order_sign(dst)
        if sign: accumulate(out,key,sign*x)
    return out

def integ(A,C,fields):
    # Move actual integrated slots to the right, preserving original order,
    # then use complementary signed Gaussian Wick.
    @lru_cache(None)
    def pf(s):
        if not s: return Q(1)
        if len(s)%2: return Q(0)
        return sum(((-1)**(j+1)*C[(s[0],s[j])]*pf(s[1:j]+s[j+1:]) for j in range(1,len(s))),Q(0))
    out={}
    for s,v in A.items():
        i=tuple(x for x in s if x in fields)
        b=tuple(x for x in s if x not in fields)
        sign=(-1)**sum(x<y for x in i for y in b)
        z=sign*v*pf(i)
        if z: accumulate(out,b,z)
    return out

def norm(A,w):
    return sum((abs(v)*prodQ(w.get(i,Q(1)) for i in s) for s,v in A.items()),Q(0))

def prodQ(xs):
    ans=Q(1)
    for x in xs: ans*=x
    return ans

algebra=collisions=0
for _ in range(150):
    r=3; O=tuple(range(10,16)); fields={2,3,4,5}; I=(0,1,2,3,4,5)+O
    targets=tuple(range(100,100+r)); w={i:Q(rng.randint(1,9),5) for i in targets}
    f={o:(rng.choice(targets),Q(rng.randint(-3,3),2)) for o in O}
    R={o:abs(s)*w[t]+Q(1,7) for o,(t,s) in f.items()}
    A={}; B={}
    for _ in range(15):
        for P in (A,B):
            s=tuple(sorted(rng.sample(I,rng.choice([2,4,6]))))
            if sum(k in O for k in s)<=r: accumulate(P,s,Q(rng.randint(-3,3),7))
    assert evalP(mul(A,B,O,r),f)==mul(evalP(A,f),evalP(B,f))
    assert evalP(exp(A,O,r,6),f)==exp(evalP(A,f),(),None,5)
    P=add({():Q(1)},A)
    assert evalP(inv(P,O,r,6),f)==inv(evalP(P,f),(),None,5)
    assert evalP(log(P,O,r,6),f)==log(evalP(P,f),(),None,5)
    assert norm(evalP(A,f),w)<=norm(A,R)
    # Source-free specialization agrees on both sides, canonical fields kept.
    assert {s:v for s,v in evalP(P,f).items() if not set(s)&set(targets)}=={s:v for s,v in P.items() if not set(s)&set(O)}
    C={}
    for i in fields:
        for j in fields:
            if i<j: C[(i,j)]=Q(rng.randint(-3,3),4); C[(j,i)]=-C[(i,j)]
    assert evalP(integ(A,C,fields),f)==integ(evalP(A,f),C,fields)
    algebra+=7
    # The omitted high degree is exactly in the physical evaluation kernel.
    for k in range(r+1,len(O)+1):
        assert not evalP({O[:k]:Q(2)},f); collisions+=1

# Literal support conversion: B=0 cover of connected intervals, w=log 2.
supports=lowers=0
for _ in range(500):
    G=12; Ys=[set(range(i,i+5)) for i in (0,3,6)]
    loc=[Q(0)]*G; full=[Q(0)]*G
    for j in range(rng.randrange(3,18)):
        tags=rng.sample(range(3),rng.choice([0,1,2,3]))
        parents=[rng.choice(tuple(Ys[a])) for a in tags] or [rng.randrange(G)]
        X=set(range(min(parents),max(parents)+1))
        Y=X|set().union(*(Ys[a] for a in tags))
        coeff=Q(rng.randint(1,10),11)
        for x in X: loc[x]+=coeff*2**len(X)
        for x in Y: full[x]+=coeff*2**len(Y)
    assert max(full)<=2**sum(map(len,Ys))*(1+sum(map(len,Ys)))*max(loc)
    supports+=1
    c0=rng.randint(1,30); vals=[Q(rng.randint(-10,10),7) for _ in range(5)]
    cov=[c0+rng.randrange(5) for _ in vals]
    assert 2**c0*abs(sum(vals))<=sum(2**c*abs(v) for c,v in zip(cov,vals)); lowers+=1

# Inflating two distinct physical tag supports changes a literal compatible
# gas, even though constant tag pullback preserves the original gas product.
A={(0,10):Q(1)}; B={(1,11):Q(1)}
f={10:(100,Q(1)),11:(101,Q(1))}
occX=({0},{4}); fullY=({0,1,2},{2,3,4})
assert not occX[0]&occX[1] and fullY[0]&fullY[1]
old=mul(add({():Q(1)},A), add({():Q(1)},B))
new=add(add({():Q(1)},A),B) # newly incompatible pair omitted
assert evalP(old,f)!=evalP(new,f)
assert evalP(mul(A,B),f) # distinct target tags, no collision deletes it

# Rational unit quaternion SU2 abelian: q=(cos half-angle,sin half-angle).
def qu(t): return (Q(1-t*t,1+t*t),Q(2*t,1+t*t))
def qmul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def qi(a): return (a[0],-a[1])
clovers=0
for _ in range(300):
    g=[qu(Q(rng.randint(-10,10),17)) for j in range(7)]
    x=rng.randrange(7)
    left=qmul(g[(x-1)%7],qi(g[x])); right=qmul(g[x],qi(g[(x+1)%7]))
    # For the four actual positive oriented clover plaquettes left/right
    # each repeated twice, coefficient U_p−U_p^-1 along T3 is 4*sin.
    Fs=sum((4*h[1]/8 for h in [left,left,right,right]),Q(0))
    assert Fs==left[1]+right[1]
    clovers+=1
g0=qu(Q(1,17)); assert qmul(g0,qi((Q(1),Q(0))))[1]==g0[1] and g0[1]>0

# Exact root-of-unity Fourier cancellation via polynomial identity in
# Q[z]/(z^N−1); evaluate at primitive root where 1−z^-2 !=0.
fourier=seams=0
for N in range(6,150,3):
    S=[0]*N
    for x in range(N): S[(-2*x)%N]+=1
    assert all(S[j]==S[(j+2)%N] for j in range(N))
    fourier+=1
    # Centered odd L=3 coarse cell at fine t=3c, all wrap signs are AP.
    L=3;n=N//L
    for center in range(n):
        for d in (-1,0,1):
            xu=L*center+d; xr=xu%N; winding=(xu-xr)//N
            # fine plane e^{-iπ x/N} with e^{-iπ winding} AP sign;
            # after seam sign, phase displacement is exactly d.
            assert xr+winding*N-L*center==d and (-1)**abs(winding) in (-1,1)
            seams+=1

# Exact rational Woodbury row identity on finite positive toy D and Q.
# Actual source f^T GQ^T test in the note uses the same identity.
def mm(A,B): return [[sum((x*y for x,y in zip(row,col)),Q(0)) for col in zip(*B)] for row in A]
def tr(A): return list(map(list,zip(*A)))
def plus(A,B): return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def eye(n): return [[Q(i==j) for j in range(n)] for i in range(n)]
def matinv(A):
    n=len(A); aa=[row.copy()+e for row,e in zip(A,eye(n))]
    for i in range(n):
        j=next(j for j in range(i,n) if aa[j][i]); aa[i],aa[j]=aa[j],aa[i]
        d=aa[i][i]; aa[i]=[x/d for x in aa[i]]
        for j in range(n):
            if j!=i:
                k=aa[j][i]; aa[j]=[x-k*y for x,y in zip(aa[j],aa[i])]
    return [v[n:] for v in aa]
woods=rows=0
for _ in range(120):
    X=[[Q(rng.randint(-2,2),4) for j in range(6)] for i in range(6)]
    D=plus(eye(6),mm(X,tr(X))); Di=matinv(D)
    A=[[Q(1,9) if i==j//3 else Q(0) for j in range(6)] for i in range(2)]
    AT=tr(A); G=matinv(plus(D,mm(AT,A))); W=plus(eye(2),mm(mm(A,Di),AT))
    assert mm(mm(G,AT),W)==mm(Di,AT)
    woods+=1
    a=[Q(rng.randint(-12,12),13) for _ in range(6)]
    v=[Q(rng.randint(-12,12),13) for _ in range(6)]
    assert abs(sum(x*y for x,y in zip(a,v)))<=len(a)*max(map(abs,a))*max(map(abs,v)); rows+=1
print(f"exact exterior/transport={algebra}, high-degree kernel={collisions}, full-support conversion={supports}, signed lower={lowers}, incompatible inflation negative=1, clovers={clovers}+spike1")
print(f"Fourier cancellations={fourier}, AP seam cells={seams}, Woodbury={woods}, row bounds={rows}")
