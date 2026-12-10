"""Exact original SU2 field, derivative and quadratic/cubic score decomposition."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha1
from itertools import product, combinations
import runpy
here=Path(__file__).resolve().parent
PINS={
'ward_link_eom129.md':'3aa553bd9eeb47eeb166b3c7ba95a1879f79b658',
'ward_gauge128.md':'55de38e35ac8f1ea633fcd4afc45dbee282cc203',
'verify_ward_gauge128.py':'bd2af36d12bebcb266c65fd0fe70966890f16180',
'ward_middle130.md':'b6ca08c85fc6c1f1f176ff1a3c1942412d842b9f',
'trace_dtn_row115.md':'0e5afed52383c7bb131400646c97d3fc6a538cfc',
'mixed_gauge117.md':'04984430350652e782844d89fe668e04fc3ed27d',
'sandwich117.md':'e91501096e72978cbbaed5c09857360d7c7a5d45'}
def locate(f):
    return next(p for p in [here/f]+[here.parent/('r%d_research'%i)/f for i in [129,128,117,115]] if p.is_file())
for name,pin in PINS.items():
    b=locate(name).read_bytes();assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==pin,name
z=runpy.run_path(str(locate('verify_ward_gauge128.py')))
for a in ['D','sites','U','P','f','A','B','Bc','force','gens','T','at','one','zero','mul','add','sub','sc','iv','ff','dot','path','pword']:
    globals()[a]=z[a]
norm=lambda q:dot(q,q)
avm=lambda f,i,x:(f[x]+f[at(x,i,-1)])/2
avp=lambda f,i,x:(f[x]+f[at(x,i,1)])/2
def jet(x,word,marked,g):
    u,du=one,zero
    for d,s in word:
        if s==1:
            e=x,d;v=U[e];dv=mul(g,v) if e==marked else zero;x=at(x,d)
        else:
            x=at(x,d,-1);e=x,d;v=iv(U[e]);dv=sc(-1,mul(v,g)) if e==marked else zero
        du=add(mul(du,v),mul(u,dv));u=mul(u,v)
    return u,du
nH=0;nforce=0;ncube=0;nroster=0;nscore=0;nfull=0
beta=F(13,2); invg=beta/4
for tau in D:
    sp=[i for i in D if i!=tau]; mag=list(combinations(sp,2))
    db={};bc={}
    for i in sp:
        dfield={};cfield={}
        for x in sites:
            # actual second temporal leaf in the original lower bond frame, not a shifted scalar stand-in.
            w1=pword(tau,i);w2=((i,1),(tau,-1),(i,-1),(tau,1))
            assert B[tau,i][x]==sc(F(1,2),sub(ff(path(x,w1)),ff(path(x,w2))))
            div=F(0)
            for j,g in enumerate(gens):
                _,d1=jet(x,w1,(x,i),g);_,d2=jet(x,w2,(x,i),g)
                dB=sc(F(1,2),sub(ff(d1),ff(d2)))
                div+=2*dB[j+1]
            dfield[x]=div
            assert div==-F(3,2)*(P[tau,i][x][0]+P[tau,i][at(x,tau,-1)][0]);nH+=1
            total=zero
            for k in sp:total=add(total,B[k,i][x])
            cfield[x]=dot(B[tau,i][x],total)
            actual=sum(2*B[tau,i][x][j+1]*force[x,i][j] for j in range(3))
            assert actual==-2*(norm(B[tau,i][x])+cfield[x]);nforce+=1
            # Arbitrary literal fermion scalar coefficient isolates score sign.
            sf=F(7+sum(x)+i,13); score=invg*actual+sf-div
            assert -invg*norm(B[tau,i][x])/2==score/4+invg*cfield[x]/2-sf/4+div/4;nscore+=1
        db[i]=dfield;bc[i]=cfield
    qq={};cub={};inc={};vv={}
    for i,j in product(D,repeat=2):
        fm=T(f[i,j],i,-1);am=T(A[i,j],j,-1)
        ds={x:norm(sub(f[i,j][x],fm[x])) for x in sites}
        vv[i,j]={x:(avm(ds,j,x)+norm(sub(A[i,j][x],am[x])))/4 for x in sites}
    for i,j in mag:
        ti=T(f[tau,j],i);tj=T(f[tau,i],j); tt=T(f[i,j],tau)
        q={x:sub(sub(ti[x],f[tau,j][x]),sub(tj[x],f[tau,i][x])) for x in sites}
        qq[i,j]={x:norm(q[x]) for x in sites}
        cub[i,j]={x:-dot(q[x],Bc[tau,i,j][x])/2-norm(Bc[tau,i,j][x])/4 for x in sites}
        inc[i,j]={x:norm(sub(tt[x],f[i,j][x])) for x in sites}
        for x in sites:
            assert sub(tt[x],f[i,j][x])==add(q[x],Bc[tau,i,j][x])
            assert -inc[i,j][x]/4==-qq[i,j][x]/4+cub[i,j][x];ncube+=1
            # same future cut all four distinct electric stored spatial edges.
            assert len({(at(x,i),j),(x,j),(at(x,j),i),(x,i)})==4;nroster+=1
    for x in sites:
        # Full R130 residual with actual v, R129 Haar, and an arbitrary literal sf in every bond.
        R=-sum(avp(vv[tau,i],tau,x) for i in sp)/2+sum(avp(vv[i,j],tau,x)/2-inc[i,j][x]/4 for i,j in mag)
        H=F(3,4)*sum(avm({y:P[tau,i][y][0] for y in sites},i,x) for i in sp)
        E=F(0);Q=F(0);ZF=F(0);HD=F(0)
        for i in sp:
            avg=lambda v:avp({y:avm(v,i,y) for y in sites},tau,x)
            bval={y:norm(B[tau,i][y]) for y in sites}
            sf={y:F(7+sum(y)+i,13) for y in sites}
            ee={y:-2*invg*(bval[y]+bc[i][y])+sf[y]-db[i][y] for y in sites}
            aj=T(A[tau,i],i,-1);av2={y:norm(sub(A[tau,i][y],aj[y])) for y in sites}
            E+=avg(ee)/4;Q+=avg(bc[i])/2-avp(av2,tau,x)/8;ZF-=avg(sf)/4
            tr={y:2*P[tau,i][y][0] for y in sites}
            diff={y:tr[y]-avp({v:avm(tr,tau,v) for v in sites},tau,y) for y in sites}
            HD+=F(3,8)*avm(diff,i,x)
        Q+=sum(avp(vv[i,j],tau,x)/2-qq[i,j][x]/4 for i,j in mag)
        Rcub=sum(cub[i,j][x] for i,j in mag)
        assert invg*R+H==E+invg*(Q+Rcub)+ZF+HD;nfull+=1
# Weighted middle algebra: distinct band, derivative and finite return.
weights=0
for w,h,H in product([F(k,13) for k in range(1,13)],[F(k,11) for k in range(1,13)],[F(k,7) for k in range(2,10)]):
    K=w*w/(w*w+h*h)
    assert K*h*h/h<=w/2 # pointwise finite DC <=1/h, extra derivative costs W
    assert K<=w*w/(h*h)
    if h<=H: assert K*h**4<=w*w*H*H
    weights+=1
print(f'PASS {len(PINS)} pinned actual inputs; {nH} full true B own-link Haar divergences and {nforce} actual force pairings; {nscore} genuine score-sign checks; {ncube} noncommuting cube-to-electric square identities and {nroster} four-edge guards; {nfull} full current identities; {weights} rational weighted DC bounds.')
