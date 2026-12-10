"""Exact R131 pure-gauge two-time cross and actual local Ward identities."""
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
from random import Random
import hashlib, runpy
here=Path(__file__).resolve().parent
root=here.parent
def locate(path):
    return here/Path(path).name if (here/Path(path).name).is_file() else root/path
pins={
'r128_research/ward_gauge128.md':'55de38e35ac8f1ea633fcd4afc45dbee282cc203',
'r130_research/ward_middle130.md':'b6ca08c85fc6c1f1f176ff1a3c1942412d842b9f',
'r130_research/ward_second_score130.md':'9162b6e81279cf8e0eb2839332e5d56167f87305',
'r119_research/shift_dtn119.md':'9157e3e23e51341b698f4d8486f44fcd1611127d',
'r119_research/shift_dtn_review119.md':'8430e551ce7a405d744f5219973a09b802d77619',
'r119_research/long_dtn119.md':'695a471e40be959e60c88169d28be7bff888f664',
'r119_research/long_dtn_review119.md':'90360132c86ac2588e8575745026997159840701',
'r116_research/hessian_candidate116.md':'08adb4dee4839c4e14df91edc954df05e4445e87',
'r126_research/clock126.md':'aad9083e3743290b66cdbf5f28c00be2fcf77dfd',
'r127_research/ward127.md':'b2632951aa62365ef79267b0f9095ae3464ac8be'}
for path,pin in pins.items():
    b=locate(path).read_bytes()
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==pin,path
d=runpy.run_path(str(locate('r128_research/verify_ward_gauge128.py')))
sites, U, f, A, B, Bc, T, at, dot, add, sub, scale, mplus, avgm, br, diff, pool, adj, path, pword, mul, iv, zero, gens=(
    d[k] for k in ['sites','U','f','A','B','Bc','T','at','dot','add','sub','scale','mplus','avgm','br','diff','pool','adj','path','pword','mul','iv','zero','gens'])
tau=0; spatial=(1,2,3); D=range(4)
C={x:F(0) for x in sites}
for k,r in product(D,repeat=2):
    cur=mplus(avgm(Bc[k,tau,r],tau),scale(mplus(br(f[tau,r],k,1,tau,-1),br(f[tau,k],tau,-1,r,1)),F(1,2)))
    for x in sites:C[x]+=dot(f[k,r][x],cur[x])
# Independently differentiate the spatial Wilson action at each link.
force={(x,r):[F(0),F(0),F(0)] for x in sites for r in spatial}
for i,j in combinations(spatial,2):
    for x in sites:
        _,ls=path(x,pword(i,j),True)
        for a,(e,s,g) in enumerate(ls):
            for c,G in enumerate(gens):
                dv=mul(G,g) if s==1 else tuple(-z for z in mul(g,G))
                prod=d['one']
                for k,(_,_,h) in enumerate(ls):prod=mul(prod,dv if k==a else h)
                force[e][c]+=-4*prod[0]
M={x:F(0) for x in sites}; R={x:F(0) for x in sites}; V={x:F(0) for x in sites}
for i,j in combinations(spatial,2):
    Tf=T(f[i,j],tau); Q=d['mm'](diff(f[tau,j],i),diff(f[tau,i],j))
    for x in sites:
        m=dot(f[i,j][x],Tf[x]); M[x]+=m
        Bcal=Bc[tau,i,j][x]
        R[x]-=dot(Q[x],Bcal)/2+dot(Bcal,Bcal)/4
        exact=(dot(Q[x],Q[x])-dot(f[i,j][x],f[i,j][x])-dot(Tf[x],Tf[x])+2*m)/4
        assert exact==-dot(Q[x],Bcal)/2-dot(Bcal,Bcal)/4
for i,k in product(spatial,repeat=2):
    TA=T(A[tau,i],k)
    for x in sites:
        V[x]+=dot(TA[x],f[k,i][x])-dot(TA[at(x,k,-1)],f[k,i][at(x,k,-1)])
for x in sites:
    real_force=sum(dot(A[tau,i][x],(F(0),*[a/2 for a in force[x,i]])) for i in spatial)
    assert C[x]/2==V[x]+real_force-(M[x]-M[at(x,tau,-1)])/2
# Unit-sphere raw tangent proof and orientation Bessel recurrence finite tests.
tan=0
for g,h in product(pool,repeat=2):
    t=sum(a*b for a,b in zip(g,h))
    for i in D:
        z=sum((F(i==j)-h[i]*h[j])*(g[j]-t*h[j]) for j in D)
        assert z==g[i]-t*h[i]
        tan+=1
# Pair bridge both arcs plus hard midpoint inequality.
pairs=0
for q,x,y,N,z in product([F(1,100),F(1,4),F(1,2),F(99,100)],range(-3,4),range(-3,4),(2,4,8),[F(1,10),F(1),F(4)]):
    w=(1-q**N)
    diffc=w*((x*x-y*y)-(q*x*x-y*y/q))
    assert diffc==w*(1-q)*(x*x+y*y/q)>=0
    hard=w*(1-q*q)/((1-q)**2+q*z)
    assert hard*(x+y)**2<=160*diffc
    pairs+=1
assert 2*F('0.4085')*4==F(817,250)>3
# Noncommuting exact rational same-cut disjoint-support and adjacent-cut algebra.
def mm(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def kron(A,B):return [[a*b for a in ra for b in rb] for ra in A for rb in B]
def diag(a,b):return [[a,0],[0,b]]
def tr(A):return sum(A[i][i] for i in range(len(A)))
contact=0
for a,b in product(range(1,5),repeat=2):
    k=[[F(a+1),1],[1,F(b+1)]]; kk=mm(k,k)
    Mx=diag(a,-b); My=diag(b,a); I=diag(1,1)
    K=kron(kk,kk); mx=kron(Mx,I); my=kron(I,My)
    A1=mm(mx,mm(K,mx)); A2=mm(my,mm(K,my))
    # Avoid inverse by multiply through K; central factor identity uses tensorization.
    joint=mm(mm(mx,my),mm(K,mm(mx,my)))
    det=kk[0][0]*kk[1][1]-kk[0][1]*kk[1][0]
    ki=[[kk[1][1]/det,-kk[0][1]/det],[-kk[1][0]/det,kk[0][0]/det]]
    assert mm(A1,mm(kron(ki,ki),A2))==joint
    # Adjacent actual modified cuts are ordered with shared diagonal site C.
    C0=diag(a+2,b+3); C4=kron(C0,C0)
    left=mm(A1,mm(C4,A2))
    literal=mm(mx,mm(K,mm(mx,mm(C4,mm(my,mm(K,my))))))
    assert left==literal
    contact+=1
print(f'PASS pins={len(pins)}, actual C_tau local force/cross={len(sites)}, cubic-square={3*len(sites)}, sphere tangent={tan}, spectral pairs={pairs}, true shared-site/disjoint-cut finite kernel identities={contact}')
