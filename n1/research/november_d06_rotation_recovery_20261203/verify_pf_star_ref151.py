#!/usr/bin/env python3
"""Independent R151 microscopic port and Bessel sampler identities; exact, finite only."""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
from math import comb, factorial
from itertools import combinations
import random, sys

root=Path(sys.argv[1]); ref=root
native=root/'critical_mass_subpole_signed_chessboard.md'
if (root/'n1').is_dir(): root=root/'n1/research/november_d06_rotation_recovery_20261203'
if not native.exists():
    native=next((x/'critical_mass_subpole_signed_chessboard.md' for x in [ref,*ref.parents] if (x/'critical_mass_subpole_signed_chessboard.md').exists()),native)
pins={'critical_mass_subpole_signed_chessboard.md':'f2f17d338387bba7ef075c905fcffe116fae9151',
'compressed_gibbs_heatbath.md':'69cec95f49d52927e6a12e564e7cd27e2de68d43','clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4','collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96','ward141.md':'39ee8a6a75d999ead31524edeff52e23edb398d1','electric_clover_candidate114.md':'b225da5a1794616ac3e306167d042ed2cbebcaf9','full_star150.md':'3dff2c43c1121c4d860eab494fdb6ccb7f3c32b2','marked_angular_flux150.md':'8c78149b5bbf8e5ce6f5f93d73200871c4cb854d'}
for name,pin in pins.items():
    p=native if name==native.name else root/name
    data=p.read_bytes()
    assert sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==pin
rng=random.Random(6215151)
def skew(n):
    a=[[F(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(i): a[i][j]=F(rng.randrange(-4,5)); a[j][i]=-a[i][j]
    return a
def pf(a):
    # Independent skew Gaussian elimination; never divides by a Pfaffian.
    a=[row.copy() for row in a]; n=len(a); val=F(1)
    for k in range(0,n,2):
        j=next((j for j in range(k+1,n) if a[k][j]),None)
        if j is None: return F(0)
        if j!=k+1:
            a[j],a[k+1]=a[k+1],a[j]
            for row in a: row[j],row[k+1]=row[k+1],row[j]
            val=-val
        h=a[k][k+1]; val*=h
        for i in range(k+2,n):
            for j in range(i+1,n):
                a[i][j]+=(a[k+1][i]*a[k][j]-a[k][i]*a[k+1][j])/h
                a[j][i]=-a[i][j]
    return val
def qmul(a,b):
    v=a[1:]; w=b[1:]; s=a[0]; t=b[0]
    return [s*t-sum(x*y for x,y in zip(v,w))]+[s*w[i]+t*v[i]+v[(i+1)%3]*w[(i+2)%3]-v[(i+2)%3]*w[(i+1)%3] for i in range(3)]
def inv(q): return [q[0]]+[-x for x in q[1:]]
def adj(q):
    v=[]
    for i in range(3):
        u=[0,0,0,0]; u[1+i]=1
        v.append(qmul(qmul(q,u),inv(q))[1:])
    return list(map(list,zip(*v)))
def mm(a,b): return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def put(a,i,j,mat,s):
    for spin in range(2):
        for l in range(3):
            for r in range(3):
                x=6*i+3*spin+l; y=6*j+3*spin+r
                a[x][y]+=s*mat[l][r]; a[y][x]-=s*mat[l][r]
def diff(a):
    return [y-x for x,y in zip(a,a[1:])]
def fit(a,d):
    for _ in range(d+1): a=diff(a)
    return all(x==0 for x in a)
def haar_power(k):
    return F(0) if k%2 else F(comb(k,k//2), (k//2+1)*4**(k//2))
def U(l):
    p=[F(1)]; q=[F(0),F(2)]
    if l==0: return p
    for _ in range(1,l):
        r=[F(0)]+[2*v for v in q]
        for j,x in enumerate(p): r[j]-=x
        p,q=q,r
    return q

# Character trace on every full exterior power of two triplet ports.
weights=[-1,0,1,-1,0,1]
for k in range(7):
    ws=[sum(weights[i] for i in ids) for ids in combinations(range(6),k)]
    assert max(map(abs,ws))<=2
    mult=[ws.count(j)-ws.count(j+1) for j in range(3)]
    assert all(x>=0 for x in mult) and sum((2*j+1)*n for j,n in enumerate(mult))==comb(6,k)
# Exact Haar power series (zonal character dimension included) before dividing by vacuum.
bcount=0
for l in range(9):
    h=U(l)
    for k in range(32):
        lhs=sum(x*haar_power(i+k) for i,x in enumerate(h))/factorial(k)
        j=(k-l)//2
        rhs=F(l+1,factorial(j)*factorial(j+l+1)*2**k) if k>=l and (k-l)%2==0 else F(0)
        assert lhs==rhs; bcount+=1
# Actual port structure of the R141 two-step numerator and AP signs:
# three 6-component spin-colour ports; arbitrary dense frozen skew background,
# two directed consecutive edges on a noncollapsed circle, and both positions
# of the varying edge. Before taking coefficients the two-hop term shares
# either its first or its last port with the tested ordinary hop.
qL=[F(1,2)]*4; qR=[F(4,5),F(0),F(3,5),F(0)]; V=adj(qL)
n=18; nchecks=0; high=False
for side in ('first','last'):
    frozen=skew(n); vac=[]; tangent=[]; full=[]; poles=[]
    for t in range(15):
        q=qmul(qL,qmul([F(1-t*t,1+t*t),F(2*t,1+t*t),F(0),F(0)],qR))
        T=adj(q); x,y=(T,V) if side=='first' else (V,T)
        a=[r.copy() for r in frozen]; put(a,0,1,x,+1); put(a,1,2,y,-1)
        f0=pf(a); vals=[f0]
        for m in range(1,7):
            a1=[r.copy() for r in a]; put(a1,0,2,mm(x,y),-m)
            vals.append(pf(a1))
        # Derivative at zero of exact degree<=6 polynomial by Newton forward basis.
        der=sum(F((-1)**(k-1),k)*sum((-1)**(k-i)*comb(k,i)*vals[i] for i in range(k+1)) for k in range(1,7))
        gauge=F(5)*q[0]*q[1]+2*q[3]-3*q[0]*q[0]+F(11,3)
        vac.append(f0); tangent.append(der); full.append(gauge*f0-der/2); poles.append(1+t*t)
    for arr,L in ((vac,4),(tangent,4),(full,6)):
        assert fit([v*d**L for v,d in zip(arr,poles)],2*L)
        nchecks+=1
    if not fit([v*d**2 for v,d in zip(vac,poles)],4): high=True
assert high, 'fixture should sample a nontrivial spin-2 vacuum'
print(f'PASS {len(pins)} exact source pins, all 7 exterior-degree characters, {bcount} rational Bessel-series coefficients, {nchecks} exact Pfaffian restrictions including both placements of the marked temporal pair; nontrivial spin 2 present.')
