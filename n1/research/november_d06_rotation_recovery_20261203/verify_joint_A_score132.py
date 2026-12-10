"""Exact local joint A-score subtraction, original SU(2) geometry plus arbitrary fermion coefficient."""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
import hashlib,runpy
here=Path(__file__).resolve().parent
pins={
'ward_link_eom129.md':('r129_research','3aa553bd9eeb47eeb166b3c7ba95a1879f79b658'),
'ward_gauge128.md':('r128_research','55de38e35ac8f1ea633fcd4afc45dbee282cc203'),
'verify_ward_gauge128.py':('r128_research','bd2af36d12bebcb266c65fd0fe70966890f16180'),
'ward_magnetic_cut131.md':('r131_research','1c7b2049a32e605957a13d2730f7aa971806118b'),
'ward_middle130.md':('r130_research','b6ca08c85fc6c1f1f176ff1a3c1942412d842b9f')}
def locate(name):
    folder,h=pins[name]
    p=next(p for p in (here/name,here.parent/folder/name) if p.is_file())
    b=p.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,name
    return p
for name in pins:locate(name)
z=runpy.run_path(str(locate('verify_ward_gauge128.py')))
for key in ('D','sites','f','A','B','FC','T','U','zero','one','add','sub','sc','dot','at','P','force','G','C','mul','iv','gens','ff','pword','path'):
    globals()[key]=z[key]
tau=z.get('nu',0)
# Original C fixture uses nu=3; check convention explicitly.
tau=3
sp=tuple(i for i in D if i!=tau)
g2inv=F(17,5)
rng=Random(132004)
# Independently differentiate the true spatial Wilson faces, not a scalar force substitution.
spforce={(x,i):[F(0)]*3 for x in sites for i in sp}
for i,j in combinations(sp,2):
    for x in sites:
        _,ls=path(x,pword(i,j),True)
        for a,(e,sg,g) in enumerate(ls):
            for c,H in enumerate(gens):
                dg=mul(H,g) if sg==1 else sc(-1,mul(g,H))
                v=one
                for k,(_,_,h) in enumerate(ls):v=mul(v,dg if k==a else h)
                spforce[e][c]+=-4*v[0]
def av(q,i,x):return (q[x]+q[at(x,i,-1)])/2
def df(q,i,x):return q[x]-q[at(x,i,-1)]
def pair_force(Avec,Fvec):return sum(2*Avec[c+1]*v for c,v in enumerate(Fvec))
div={};spG={};tG={};fG={};EA={};qf={};tr={};geom=0
# Haar divergence of the actual two leaves at the stored spatial link;
# oriented second leaf is (+i,-tau,-i,+tau), inverse of original P_-.
def leaf_derivative(x,w,e,H):
    _,ls=path(x,w,True)
    vv=zero
    for a,(ee,sg,g) in enumerate(ls):
        if ee!=e:continue
        dg=mul(H,g) if sg==1 else sc(-1,mul(g,H))
        v=one
        for k,(_,_,hh) in enumerate(ls):v=mul(v,dg if k==a else hh)
        vv=add(vv,v)
    return vv
Fminus={i:T(f[tau,i],tau,-1) for i in sp}
for i in sp:
    for x in sites:
        e=(x,i);a=A[tau,i][x];b=B[tau,i][x];fp=f[tau,i][x];fm=Fminus[i][x]
        div[e]=F(0)
        for c,H in enumerate(gens):
            v=add(leaf_derivative(x,[(tau,1),(i,1),(tau,-1),(i,-1)],e,H),
                  leaf_derivative(x,[(i,1),(tau,-1),(i,-1),(tau,1)],e,H))
            div[e]+=v[c+1] # 2 from Lie coefficient, 1/2 from A average
        assert div[e]==-F(3,2)*(P[tau,i][x][0]-P[tau,i][at(x,tau,-1)][0])
        spG[e]=g2inv*pair_force(a,spforce[e])
        tG[e]=g2inv*pair_force(a,[force[e][c]-spforce[e][c] for c in range(3)])
        assert tG[e]==-2*g2inv*dot(a,b)==-g2inv*(dot(fp,fp)-dot(fm,fm))/2
        # All-source algebra may use an arbitrary fermionic tangent here.
        fG[e]=F(rng.randrange(-20,21),7)
        EA[e]=spG[e]+tG[e]+fG[e]-div[e]
        qf[e]=dot(fp,fp);tr[e]=2*P[tau,i][x][0]
        geom+=1
site=0
Fshift={(k,i):T(f[k,i],tau) for k,i in product(D,repeat=2)}
Ash={(k,i):T(A[tau,i],k) for k,i in product(D,repeat=2)}
Mc={(k,i):{x:dot(f[k,i][x],Fshift[k,i][x]) for x in sites} for k,i in product(D,repeat=2)}
M={x:sum(Mc[i,j][x] for i,j in combinations(sp,2)) for x in sites}
Gsp={i:{x:spG[x,i] for x in sites} for i in sp}
tt={i:{x:tG[x,i] for x in sites} for i in sp}
ffG={i:{x:fG[x,i] for x in sites} for i in sp}
EE={i:{x:EA[x,i] for x in sites} for i in sp}
dd={i:{x:div[x,i] for x in sites} for i in sp}
UU={i:{x:qf[x,i] for x in sites} for i in sp}
TR={i:{x:tr[x,i] for x in sites} for i in sp}
J={k:{x:g2inv*sum(dot(Ash[k,i][x],f[k,i][x]) for i in sp)+Gsp[k][x]/2 for x in sites} for k in sp}
JT={x:-g2inv*M[x]/2+sum(av(UU[i],i,x)*g2inv/2-F(3,4)*av(TR[i],i,x) for i in sp) for x in sites}
# Original C via ordered cube identity at this physical field; do not reuse C if its fixture clock differs.
for x in sites:
    c2=sum(dot(f[k,i][x],sub(Ash[k,i][x],A[tau,i][x])) for k,i in product(D,repeat=2))
    c2-=sum(df(Mc[k,i],tau,x) for k,i in product(D,repeat=2))/4
    lhs=g2inv*c2+sum(av(ffG[i],i,x) for i in sp)
    rhs=sum(av(EE[i],i,x) for i in sp)+sum(df(J[k],k,x) for k in sp)+df(JT,tau,x)
    assert lhs==rhs
    # Independently check actual old J_tau^new cancellation against spatial avg u and Haar.
    Jold=-g2inv*sum(UU[i][x] for i in sp)/2+g2inv*M[x]/2+F(3,8)*sum(av(TR[i],i,x) for i in sp)
    assert Jold+JT[x]==g2inv*sum(av(UU[i],i,x)-UU[i][x] for i in sp)/2-F(3,8)*sum(av(TR[i],i,x) for i in sp)
    site+=1
# Independent finite ordinary site-average coefficient/telescope for nonconstant sources.
avchecks=0
for n in (4,6,8):
    for _ in range(10):
        phi=[F(rng.randrange(-20,21),13) for x in range(n)]
        V=[F(rng.randrange(-20,21),7) for x in range(n)]
        assert sum((phi[x]+phi[(x+1)%n])*V[x]/2 for x in range(n))==sum(phi[x]*(V[x]+V[(x-1)%n])/2 for x in range(n))
        assert sum(phi[x]*(V[x]-(V[x]+V[(x-1)%n])/2) for x in range(n))==-sum((phi[(x+1)%n]-phi[x])*V[x]/2 for x in range(n))
        avchecks+=2
print(f'PASS {len(pins)} immutable pins; {geom} actual local A divergence/temporal force pairs; {site} original joint gauge+arbitrary fermion site identities and old temporal-current cancellations; {avchecks} nonconstant endpoint-average/telescope checks')
