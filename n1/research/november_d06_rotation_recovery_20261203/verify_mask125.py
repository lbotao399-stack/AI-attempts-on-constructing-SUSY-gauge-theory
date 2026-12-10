"""Exact finite receipts for D06/R125. Modular integer matrices, NOT measured covariance."""
from hashlib import sha1
from pathlib import Path
from itertools import permutations, combinations, product
from fractions import Fraction as F
from math import factorial
import numpy as np
root=Path(__file__).resolve().parent.parent
def pin(path, want):
    b=(root/path).read_bytes()
    assert sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==want
pin('r124_research/mask124.md','b975373b025512b543e4e9449a160a1122cdaecc')
pin('r124_research/dense124.md','29d3366bb617ea97b26ad6bab0308d6a18b34c68')
pin('r124_research/island124.md','da3c8eb6d2d8d32edc139ccf0e060baea2f2407c')
pin('r123_research/signed123.md','f1d90fae9eadd10df40b50ccddfdfe054cd8d5aa')
pin('r118_research/literal_tail118.md','1d9ccb18d5b4af6cdc54680daa4935c7cf584c08')
w,wide,kap=F(221,100),F(2212,1000),F(12501,100000)
delta=1-6*kap*(wide+1/wide)/2
assert delta>F(1,1250) and delta-6*kap*wide*F(2,100000)>F(1,2000)
assert 7*2000*(1+400000)**3<10**22
q=w/wide;j=200000
assert q==F(1105,1106) and 2*F(1105,1106)**1105<=1
assert q*((2*j+3)*F(1,2*j+1))**2<F(1999,2000)
assert j//1105>=180 and 10**30*2000*(2*j+1)**2<2**180
x=F(7929,10000)
assert sum(x**k/factorial(k) for k in range(23))+x**23/factorial(23)/(1-x/24)<w
assert F(473,1000)*x>F(3,8)

# Native regular spatial B on an even full 4^3 torus, 3-vector adjoint,
# seam signs on all axes, nonsimultaneously-diagonal real SO(3) transports.
# Work in F_10007: identity checks exact in this fixture; no inferred positivity.
P,N=10007,4
points=list(product(range(N),repeat=3)); lmap={x:i for i,x in enumerate(points)}
n=3*len(points); Id=np.eye(n,dtype=np.int64)
rt=[np.array(r,dtype=np.int64) for r in (
 ((1,0,0),(0,0,-1),(0,1,0)),((0,0,1),(0,1,0),(-1,0,0)),
 ((0,-1,0),(1,0,0),(0,0,1)),((0,1,0),(0,0,1),(1,0,0)))]
def mul(a,b): return (a @ b)%P # n(P-1)^2 < 2^63
def inverse(a):
    m=np.hstack((a.copy()%P,Id.copy()))
    for col in range(n):
        piv=col+int(np.flatnonzero(m[col:,col])[0]);m[[col,piv]]=m[[piv,col]]
        row=m[col]*pow(int(m[col,col]),-1,P)%P
        coef=m[:,col].copy();coef[col]=0
        m=(m-coef[:,None]*row[None,:])%P;m[col]=row
    assert np.array_equal(m[:,:n],Id)
    return m[:,n:]
def subids(mask): return [i for i in range(16) if not(i&~mask)]
def alternating(mask,M):
    return sum((-1 if (mask^s).bit_count()%2 else 1)*M[s] for s in subids(mask))%P
# Three independent marked bonds, including an AP seam; fourth token consists of
# multiple actual bonds so the mixed 'shell token' is separately exercised.
targets=[((3,0,0),0),((0,0,0),1),((0,1,0),2)]
band={((1,1,0),0),((1,1,0),1),((1,1,0),2),((1,1,1),1)}
base=Id.copy();v=[np.zeros_like(Id) for i in range(4)]
for p in points:
    for d in range(3):
        nb=list(p);nb[d]=(p[d]+1)%N
        a,b=3*lmap[p],3*lmap[tuple(nb)];Q=rt[(sum((i+1)*p[i] for i in range(3))+d)%len(rt)]
        hop=pow(8,-1,P)*(-1 if p[d]==N-1 else 1)*Q
        token=targets.index((p,d)) if (p,d) in targets else (3 if (p,d) in band else None)
        if token is None:
            base[a:a+3,b:b+3]-=hop;base[b:b+3,a:a+3]-=hop.T
        else:
            v[token][a:a+3,b:b+3]+=hop;v[token][b:b+3,a:a+3]+=hop.T
M={}
for mask in range(16):
    A=(base-sum(v[i] for i in range(4) if mask&(1<<i)))%P
    M[mask]=inverse(A);assert np.array_equal(mul(A,M[mask]),Id)
for mask in range(1,16):
    D=alternating(mask,M)
    rec=mul(M[mask],sum(mul(v[i],alternating(mask^(1<<i),M))
                           for i in range(4) if mask&(1<<i))%P)
    assert np.array_equal(rec,D) and np.any(D)
    res=np.zeros_like(Id)
    for order in permutations(i for i in range(4) if mask&(1<<i)):
        left=M[mask];s=mask
        for i in order:
            s^=1<<i;left=mul(mul(left,v[i]),M[s])
        res=(res+left)%P
    assert np.array_equal(res,D)
# No extra factorial: distinct site sets with order vs. injective ordered tuples.
for k in range(7):
    A=[t for c in combinations(range(6),k) for t in permutations(c)]
    B=list(permutations(range(6),k));assert len(set(A))==len(A) and set(A)==set(B)
# Möbius on exclusive, commonly varying integer grades; actual threshold is on sum.
cases=0
for g in product(range(4),repeat=5):
    g=tuple(j if j>=2 else 0 for j in g)
    act=[i for i,j in enumerate(g) if j]
    for threshold in (3,7,11):
        val=0
        for k in range(len(act)+1):
            for c in combinations(act,k):
                b=sum((-1)**(k-s)*int(sum(g[i] for i in sub)>=threshold)
                      for s in range(k+1) for sub in combinations(c,s))
                assert abs(b)<=2**k and (not b or sum(g[i] for i in c)>=threshold)
                val+=b
        assert val==int(sum(g)>=threshold);cases+=1
print('PASS 5 immutable inputs; rational gap, chain sum, reserve and fixed-floor tail; 16 original 192x192 AP Wilson corner inverses over F_10007, 15 alternating/order identities (including multi-bond token), 7 injective-order counts,',cases,'integer multigrade cases.')
