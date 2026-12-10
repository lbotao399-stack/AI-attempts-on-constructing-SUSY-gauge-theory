"""Independent finite rational review for actual same-law stratified identities.
This fixture does not simulate the Wilson field or prove asymptotic response."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from pathlib import Path
from hashlib import sha1
ROOT=Path(__file__).resolve().parent
pins={
'd06_r78/compressed_gibbs_heatbath.md':'69cec95f49d52927e6a12e564e7cd27e2de68d43',
'd06_r87/actual_scalar_source_entropy.md':'ef917c7b875f30f4472b435d31505faea48424c1',
'd06_r84/center_quotient_covariant_transport.md':'cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9',
'd06_r88/actual_point_to_set_entropy.md':'1bb8327d30bf2bf15093d0ae8a1da4642cb2a4e4',
'r126_research/soft_center126.md':'9c1f42ff94315a723d67aa61c525a71352a70ed0',
'r127_research/soft127.md':'8befc7180a636b7208879086355386cc75bf18de',
'r128_research/soft_score128.md':'13fc3a09b0082a92be56ad6121de07b2ff2c8bec',
'r130_research/soft_gate130.md':'aae4e7d0b04257f692db6771832032c8b73293f4',
'r130_research/soft_response130.md':'166c4df2f8e82e7e1467b40d68e73bdcf364ef2f'}
for name,h in pins.items():
    p=ROOT/Path(name).name
    if not p.exists(): p=ROOT.parent/name
    data=p.read_bytes()
    assert sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==h,name
# state = (observed mass,x,chi,w,x',chi',w',hidden source bit)
# simultaneous x,x' negation is sigma, every label even.
states=list(product((0,1),(-1,1),(0,1),(0,1),(-1,1),(0,1),(0,1),(0,1)))
def normalize(d):
    total=sum(d.values())
    return {s:Q(v,total) for s,v in d.items()}
def marginal(mu,key):
    out=defaultdict(Q)
    for s,p in mu.items(): out[key(s)]+=p
    return out
def project(mu,F,key):
    numer=defaultdict(Q); denom=marginal(mu,key)
    for s,p in mu.items(): numer[key(s)]+=p*F[s]
    return {s:numer[key(s)]/denom[key(s)] for s in mu}
def norm2(mu,F):return sum(mu[s]*F[s]**2 for s in mu)
def minus(F,G):return {s:F[s]-G[s] for s in F}
def tilt(mu,F):
    n=norm2(mu,F)
    return {s:mu[s]*F[s]**2/n for s in mu}
def l1(P,Q_):return sum(abs(P.get(s,0)-Q_.get(s,0)) for s in set(P)|set(Q_))
mass=lambda s:s[:1]
Y=lambda s:s[:4]; Yp=lambda s:(s[0],*s[4:7])
z=lambda s:(s[0],s[3],s[6]); B=lambda s:(z(s),s[1]); C=lambda s:(z(s),s[4])
R=lambda s:(Yp(s),s[3]); G=lambda s:s[2]==0
O=lambda s:(s[0],s[3]^s[5],s[1]*s[4]) # deliberately nonnested
checks=0
for bias in (1,3,7):
    # actual positive law with side dependence and two sector labels
    # source hidden bit depends only Y; reference removes cross term.
    def side(s):
        m,x,c,w,y,d,v,t=s
        return (1+(m+1)*c)*(1+2*d)*(1+w)*(1+3*v)*(1+t*(1+c+w))
    def cross(s):
        m,x,c,w,y,d,v,t=s
        return 1+bias*((x==y)+(w==v)*(c==d))
    # Keep observed mass prior same in both experiments (independent of normalization at mass).
    def per_mass(weights):
        ret={}
        for m in (0,1):
            ret.update({s:p*Q(1,2) for s,p in normalize({s:weights(s) for s in states if s[0]==m}).items()})
        return ret
    mu=per_mass(lambda s:side(s)*cross(s)); rho=per_mass(side)
    F={s:s[1]*(1+s[2]*3+s[7]+s[0]) for s in states}
    f=project(mu,F,Y); h=project(mu,F,R)
    fh=project(mu,F,B); gh=project(mu,F,C)
    assert project(mu,F,lambda s:(Y(s),Yp(s)))==f
    assert project(mu,f,R)==h and project(mu,f,B)==fh and project(mu,h,C)==gh
    assert set(project(mu,fh,z).values())=={0}
    e=norm2(mu,f); eh=norm2(mu,fh); E=norm2(mu,minus(f,fh))
    E2=norm2(mu,minus(h,gh))
    L=norm2(mu,minus(f,h)); M=norm2(mu,minus(f,gh))
    Lh=norm2(mu,minus(fh,project(mu,fh,C)))
    assert e-eh==E and M==L+E2
    assert L==e-norm2(mu,h)
    assert L<=e-norm2(mu,project(mu,F,Yp))
    # Both parties' conditional law and marginal ratios with b^6.
    b=min([mu[s]/rho[s] for s in states]+[rho[s]/mu[s] for s in states])
    pj=marginal(mu,lambda s:(z(s),s[1],s[4])); rj=marginal(rho,lambda s:(z(s),s[1],s[4]))
    pz=marginal(mu,z); rz=marginal(rho,z)
    pb=marginal(mu,B); pc=marginal(mu,C); rb=marginal(rho,B); rc=marginal(rho,C)
    for zz,x,y in pj:
        assert rj[zz,x,y]*rz[zz]==rb[zz,x]*rc[zz,y]
        assert b*b <= (pj[zz,x,y]/pz[zz])/(rj[zz,x,y]/rz[zz]) <= 1/(b*b)
        assert pj[zz,x,y]/pz[zz] >= b**6*pb[zz,x]*pc[zz,y]/pz[zz]**2
        checks+=1
    assert norm2(mu,project(mu,fh,C)) <= (1-b**6)**2*eh
    # SAME actual nonnested redraw kernel: L1 is exactly preserved.
    nf=tilt(mu,f); nh=tilt(mu,fh)
    po=marginal(mu,O)
    joint=lambda tilt_:{(s,t):tilt_[s]*mu[t]/po[O(s)] for s in states for t in states if O(s)==O(t)}
    assert l1(joint(nf),joint(nh))==l1(nf,nh)
print(f'PASS {len(pins)} pins, {checks} product-minorization fixtures; Markov/refined projections, sector centering, orthogonal loss, exact same-kernel joint L1.')
