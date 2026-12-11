"""Exact finite checks of Wilson D06 R152 orbit algebra. No simulation of Wilson fields."""
from fractions import Fraction as Q
from itertools import permutations, product, combinations
from math import prod
P=list(permutations(range(3)))
pairs=list(combinations(range(3),2))
def routes(K):
    w={p:prod(K[j][p[j]] for j in range(3)) for p in P}
    Z=sum(w.values()); w={p:Q(v,Z) for p,v in w.items()}
    M=[[sum(w[p] for p in P if p[i]==j) for j in range(3)] for i in range(3)]
    assert all(sum(row)==1 for row in M) and all(sum(row)==1 for row in zip(*M))
    return M,w
def mul(A,B): return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def app(A,x): return [dot(row,x) for row in A]
def ctr(x): return [v-Q(sum(x),len(x)) for v in x]
def sel(K,a,b): return [[K[i][j] for j in b] for i in a]
def rawcov(f,g): return dot(ctr(f),g)/2
# Two unequal directional kernels, same source tilt, nonflat one-layer weights.
ka=[[3,5],[2,11]]; kb=[[7,2],[5,13]]; layers=[[2,3],[7,4],[3,1]]
f0=[-7,2]; g0=[11,3]
seq=list(product(range(2),repeat=3))
def wt(s): return prod(layers[i][s[i]] for i in range(3))*ka[s[0]][s[1]]*kb[s[1]][s[2]]
z=sum(map(wt,seq))
Ef=Q(sum(wt(s)*f0[s[0]] for s in seq),z); Eg=Q(sum(wt(s)*g0[s[2]] for s in seq),z)
target=Q(sum(wt(s)*f0[s[0]]*g0[s[2]] for s in seq),z)-Ef*Eg
sums=[0]*6
# First difference with fixed end calibration; sums keyed by each ordered exterior triple.
fixed={}
for tup in product(seq,repeat=3):
    a,b,c=map(list,zip(*tup)); w=prod(map(wt,tup)); f=[f0[i] for i in a]; g=[g0[i] for i in c]
    A,_=routes(sel(ka,a,b)); B,_=routes(sel(kb,b,c))
    T=mul(A,B); raw=rawcov(f,g); trans=dot(ctr(f),app(T,ctr(g)))/2
    orbit_gate=(sum(a)%2)==0 and (sum(c)>0)
    pair=Q((f[0]-f[1])*(g[0]-g[1]),2)
    for j,v in enumerate((raw,trans,raw*orbit_gate,trans*orbit_gate,pair*orbit_gate,pair)):
        sums[j]+=w*v
    key=tuple(c); L=fixed.setdefault(key,[0,0])
    L[0]+=w*(f[0]-f[1]); L[1]+=w*dot(f,app(T,[1,-1,0]))
assert sums[0]==sums[1]==sums[5]==target*z**3 and sums[2]==sums[3]==sums[4]
assert all(a==b for a,b in fixed.values())
# All nine 2x2 direct exchanges saturated; three-way contraction tested exactly.
e=Q(1,1000); K=[[1,1,e],[e,1,1],[1,e,1]]
M,w=routes(K)
twos=[]
for i,j in pairs:
    for l,m in pairs:
        p=K[i][l]*K[j][m]; q=K[i][m]*K[j][l]; twos.append(abs(Q(p-q,p+q)))
assert min(twos)==(1-e)/(1+e)
# Singular values coincide on centered plane for this cyclic M. Check quadratic form on basis.
for x in ([1,-1,0],[0,1,-1],[1,0,-1]):
    y=app(M,x); assert dot(y,y)<Q(1,4)*dot(x,x)
mats=[[[1,1,0],[1,1,0],[0,0,1]],[[1,0,0],[0,1,1],[0,1,1]]]
A,B=(routes(k)[0] for k in mats); C=mul(A,B)
for a,b in product(range(-5,6),repeat=2):
    x=[a,b,-a-b]; y=app(C,x)
    assert 2*dot(x,x)-8*dot(y,y)==(x[1]-x[2])**2
assert app(A,[1,1,-2])==[1,1,-2] and app(B,[-2,1,1])==[-2,1,1]
print("PASS 512 independent triple paths: full actual sample covariance, restricted raw/routed/pair terms, all 8 fixed exterior contrasts; all nine strong pair minors vs cyclic contraction <1/2; two rotating preserved axes; rational arithmetic only")
# Signed character (not det of the standard transfer): three fixed distinct true exteriors,
# three unequal endpoint source readings, nonzero normalized pressure determinant.
s3=list(range(3)); aa=[[3,8,2],[7,2,3],[4,1,9]]; bb=[[7,2,5],[5,9,3],[2,4,5]]
ell=[[2,7,3],[5,4,1]]
mark=[[1,1,1],[1,2,4],[1,Q(1,2),Q(1,4)]]
def sg(p): return (-1)**sum(p[i]>p[j] for i,j in combinations(s3,2))
def det(k): return sum(sg(p)*prod(k[i][p[i]] for i in s3) for p in P)
def pairw(a,b,c): return ell[0][a]*ell[1][b]*aa[a][b]*bb[b][c]
zz=[sum(pairw(a,b,c) for a,b in product(s3,repeat=2)) for c in s3]
D=[[Q(sum(pairw(a,b,c)*mark[j][a] for a,b in product(s3,repeat=2)),zz[c]) for c in s3] for j in s3]
def parityfactor(K): return Q(det(K),sum(prod(K[i][p[i]] for i in s3) for p in P))
d0=d1=Q(0)
for abc in product(s3,repeat=6):
    a,b=abc[:3],abc[3:]; ww=prod(pairw(a[i],b[i],i) for i in s3)
    A=[[mark[j][a[i]] for i in s3] for j in s3]; d0+=ww*det(A)
    d1+=ww*det(A)*parityfactor(sel(aa,a,b))*parityfactor(sel(bb,b,s3))
assert d0==d1==det(D)*prod(zz) and d0!=0
print("PASS exact nonzero finite-tilt normalized pressure determinant, 729 ordered histories, fixed three distinct exteriors, signed parity vs standard channel")
