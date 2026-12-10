"""Independent R130 second-score audit on an actual 4^4 lattice.
Native Dot, no Codex. Explicit differentiated loop factors and full
noncommuting quaternion field, with AP endpoint tangent check.
"""
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
import hashlib
HERE=Path(__file__).resolve().parent
PINS={
'ward_link_eom129.md':'3aa553bd9eeb47eeb166b3c7ba95a1879f79b658',
'ward_gauge128.md':'55de38e35ac8f1ea633fcd4afc45dbee282cc203',
'ward_middle130.md':'b6ca08c85fc6c1f1f176ff1a3c1942412d842b9f',
'ward127.md':'b2632951aa62365ef79267b0f9095ae3464ac8be',
'trace_dtn_row115.md':'0e5afed52383c7bb131400646c97d3fc6a538cfc',
'gauge_complete117.md':'2a6604dd1f7e613df28337978b9809bd6a825990',
'electric_clover_candidate114.md':'b225da5a1794616ac3e306167d042ed2cbebcaf9',
}
for n,h in PINS.items():
    opts=[HERE/n]+[HERE.parent/f'r{k}_research'/n for k in (129,128,127,117,115,114)]
    p=next(p for p in opts if p.is_file());b=p.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,(n,h)
v0=(Q(0),)*3
one=(Q(1),)+v0
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def sc(c,x):return tuple(c*a for a in x)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def ip(x,y):return 4*dot(x,y)
def cross(x,y):return (x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0])
@lru_cache(maxsize=200000)
def mul(a,b):
    x,y=a[0],a[1:];s,t=b[0],b[1:]
    return (x*s-dot(y,t),)+add(add(sc(x,t),sc(s,y)),cross(y,t))
def inv(a):return a[:1]+sc(-1,a[1:])
def rot(a,f):return mul(mul(a,(Q(0),)+f),inv(a))[1:]
def uq(v):
    n=1+dot(v,v)
    return (Q(2-n,n),)+tuple(Q(2*a,n) for a in v)
def norm(a):return ip(a,a)
def sumv(xs):
    out=v0
    for x in xs:out=add(out,x)
    return out
def avg(a,b):return sc(Q(1,2),add(a,b))
N=4;D=tuple(range(4));tau=0;sp=(1,2,3);sites=list(product(range(N),repeat=4))
def at(x,i,s=1):return tuple((a+s)%N if i==k else a for k,a in enumerate(x))
pool=[one,uq((1,0,0)),uq((0,1,1)),uq((1,1,1)),uq((-1,2,0)),uq((2,1,-1))]
# Noncommuting deterministic all-field fixture (neither flat nor a linearized jet).
U={(x,i):pool[(7*x[0]+3*x[1]+5*x[2]+11*x[3]+2*i+x[(i+1)%4]*x[(i+2)%4])%len(pool)]
   for x in sites for i in D}
gen=[(Q(0),)+tuple(Q(int(a==b),2) for b in range(3)) for a in range(3)]
def path(x,steps,e=None,T=None):
    y=x;out=one;hits=0
    for i,s in steps:
        z=at(y,i,s);key=(y,i) if s==1 else (z,i)
        u=U[key] if s==1 else inv(U[key])
        if e==key:
            hits+=1
            u=mul(T,u) if s==1 else mul(u,sc(-1,T))
        out=mul(out,u);y=z
    assert y==x
    if e is not None: assert hits==1,(x,steps,e,hits)
    return out
def steps(r,s):return ((r,1),(s,1),(r,-1),(s,-1))
P={(x,r,s):path(x,steps(r,s)) for x in sites for r,s in product(D,repeat=2)}
f={(x,r,s):p[1:] for (x,r,s),p in P.items()}
def trans(field,x,i,s=1):
    y=at(x,i,s);u=U[x,i] if s==1 else inv(U[y,i]);return rot(u,field[y])
F={(r,s):{x:f[x,r,s] for x in sites} for r,s in product(D,repeat=2)}
A={};B={};v={}
for r,s in product(D,repeat=2):
    A[r,s]={x:avg(F[r,s][x],trans(F[r,s],x,r,-1)) for x in sites}
    B[r,s]={x:sc(Q(1,2),sub(F[r,s][x],trans(F[r,s],x,r,-1))) for x in sites}
    a_sq={x:norm(sub(F[r,s][x],trans(F[r,s],x,r,-1))) for x in sites}
    v[r,s]={x:((a_sq[x]+a_sq[at(x,s,-1)])/2+norm(sub(A[r,s][x],trans(A[r,s],x,s,-1))))/4 for x in sites}
# Direct independent own-link trace derivative of all 6 restricted Wilson faces.
force_count=div_count=end_count=0;nonzero_div=0;beta=Q(37);g_inv=beta/4
E={};Zf={};divB={};C={}
for x in sites:
    for i in sp:
        e=(x,i)
        rawp=P[x,tau,i]
        rawm=P[at(x,tau,-1),tau,i]
        past_steps=((i,1),(tau,-1),(i,-1),(tau,1))
        pm=path(x,past_steps)
        assert pm[0]==rawm[0] and pm[1:]==trans(F[tau,i],x,tau,-1)
        # B contains half (forward minus transported backward).
        assert B[tau,i][x]==sc(Q(1,2),sub(rawp[1:],pm[1:]))
        acc=Q(0)
        for a,T in enumerate(gen):
            dplus=path(x,steps(tau,i),e,T)
            dminus=path(x,past_steps,e,T)
            assert dplus==mul(rawp,sc(-1,T))
            assert dminus==mul(T,pm)
            # color components of f are 2 times vector, the B factor 1/2 cancels.
            acc+=dplus[a+1]-dminus[a+1]
            force=-4*sum(path(y,steps(k,i),e,T)[0]
                         for k in D if k!=i for y in (x,at(x,k,-1)))
            assert force==-4*sum(B[k,i][x][a] for k in D if k!=i)
            force_count+=1
        divB[x,i]=acc
        assert acc==-Q(3,2)*(rawp[0]+rawm[0])
        nonzero_div+=acc!=0;div_count+=1
        c=sumv(B[k,i][x] for k in sp if k!=i);C[x,i]=c
        b=B[tau,i][x]
        # Artificial numerical scalar Z_f only tests the algebraic placement;
        # the actual original two-end tangent is checked separately below.
        zf=Q(3*(x[0]+1)-2*i,7);Zf[x,i]=zf
        ze_g=-2*g_inv*(norm(b)+ip(b,c));E[x,i]=ze_g+zf-acc
        assert -g_inv*norm(b)/2==E[x,i]/4+g_inv*ip(b,c)/2-zf/4+acc/4
        # Original two endpoint adjoint tangent from actual left group variation.
        u=U[e];bv=(Q(0),)+b;du=mul(bv,u);dinv=mul(inv(u),sc(-1,bv))
        seam=-1 if x[i]==N-1 else 1
        for vec in ((Q(1),Q(0),Q(0)),(Q(0),Q(1),Q(0)),(Q(0),Q(0),Q(1))):
            pure=(Q(0),)+vec
            df=add(mul(mul(du,pure),inv(u)),mul(mul(u,pure),dinv))
            dr=add(mul(mul(dinv,pure),u),mul(mul(inv(u),pure),du))
            assert sc(seam,df[1:])==sc(2*seam,cross(b,rot(u,vec)))
            assert sc(seam,dr[1:])==sc(-2*seam,rot(inv(u),cross(b,vec)))
            end_count+=2
assert nonzero_div>0
# Exact Bianchi substitution: use both genuine covariant differences
# and the actual six relative face words, in their pinned R128 order.
def Df(r,s,x,k):return sub(trans(F[r,s],x,k),F[r,s][x])
def avp(d,x,i):return (d[x]+d[at(x,i)])/2
def avm(d,x,i):return (d[x]+d[at(x,i,-1)])/2
q={};cub={};mc={};sqcount=0;cube_count=0;distinct=0
for x in sites:
    for i,j in product(sp,repeat=2):
        if i>=j:continue
        qij=sub(Df(tau,j,x,i),Df(tau,i,x,j));q[x,i,j]=qij
        bf=sumv([Df(i,j,x,tau),Df(j,tau,x,i),Df(tau,i,x,j)])
        # The six plaquette words Q_l from R128 §2 with (tau,i,j).
        a,b,c=tau,i,j
        qs=(P[x,a,b],
            mul(mul(U[x,b],P[at(x,b),a,c]),inv(U[x,b])),
            P[x,b,c],
            mul(mul(U[x,c],inv(P[at(x,c),a,b])),inv(U[x,c])),
            inv(P[x,a,c]),
            mul(mul(U[x,a],inv(P[at(x,a),b,c])),inv(U[x,a])))
        prod_q=one
        for t in qs:prod_q=mul(prod_q,t)
        assert prod_q==one and bf==sc(-1,sumv(t[1:] for t in qs))
        cube_count+=1
        assert Df(i,j,x,tau)==add(qij,bf)
        cub[x,i,j]=-ip(qij,bf)/2-norm(bf)/4
        mc[x,i,j]=-norm(Df(i,j,x,tau))/4
        assert mc[x,i,j]==-norm(qij)/4+cub[x,i,j]
        edges=((at(x,i),j),(x,j),(at(x,j),i),(x,i))
        assert len(set(edges))==4;distinct+=1
        sqcount+=1
# Full pointwise temporal diagonal identity (no shifted-source or Hessian approximation).
mix={}
for i in sp:
    mix[i]={x:ip(B[tau,i][x],C[x,i]) for x in sites}
    for x in sites:
        assert v[tau,i][x]==(norm(B[tau,i][x])+norm(B[tau,i][at(x,i,-1)]))/2+norm(sub(A[tau,i][x],trans(A[tau,i],x,i,-1)))/4
Qe={i:{x:E[x,i] for x in sites} for i in sp}; Qf={i:{x:Zf[x,i] for x in sites} for i in sp}
Tr={i:{x:2*P[x,tau,i][0] for x in sites} for i in sp}
diagcount=0
for x in sites:
    R=(-sum(avp(v[tau,i],x,tau) for i in sp)/2
       +sum(avp(v[i,j],x,tau)/2+mc[x,i,j] for i in sp for j in sp if i<j))
    H=Q(3,8)*sum(avm(Tr[i],x,i) for i in sp)
    Qmain=Q(0);Hdiff=Q(0);scores=Q(0);ferm=Q(0)
    for i in sp:
        Qmain+=(avm(mix[i],x,i)+avm(mix[i],at(x,tau),i))/4
        Vari={y:norm(sub(A[tau,i][y],trans(A[tau,i],y,i,-1))) for y in (x,at(x,tau))}
        Qmain-=avp(Vari,x,tau)/8
        trplus=(avm(Tr[i],x,i)+avm(Tr[i],at(x,tau),i))/2
        trminus=(avm(Tr[i],x,i)+avm(Tr[i],at(x,tau,-1),i))/2
        Hdiff+=Q(3,8)*(avm(Tr[i],x,i)-(trplus+trminus)/2)
        scores+=(avm(Qe[i],x,i)+avm(Qe[i],at(x,tau),i))/8
        ferm-=(avm(Qf[i],x,i)+avm(Qf[i],at(x,tau),i))/8
    Qmain+=sum(avp(v[i,j],x,tau)/2-norm(q[x,i,j])/4 for i in sp for j in sp if i<j)
    cubic=sum(cub[x,i,j] for i in sp for j in sp if i<j)
    assert g_inv*R+H==scores+g_inv*Qmain+g_inv*cubic+ferm+Hdiff
    diagcount+=1
# Positive thermal weight bound from exact one-dimensional elementary prices.
wc=0
for a,b,c in product(range(1,12),range(1,12),range(1,12)):
    w=Q(a,120);h=Q(b,90);cutoff=Q(c*20+4);K=w*w/(w*w+h*h)
    assert h*h*K*min(cutoff,1/h)<=w/2
    if h*h>=w: # alpha=1/2, so h>=sqrt(w)
        assert K<=w
    wc+=1
print('PASS independent second score:',len(PINS),'pins;',force_count,'true link force components;',div_count,'direct contracted Haar sums;',
      end_count,'seamed adjoint endpoint tangents;',cube_count,'actual cube identities;',sqcount,'Bianchi square expansions;',
      distinct,'same future cut edge rosters;',diagcount,'full diagonal score/Haar identities;',wc,'weighted thermal inequalities.')
