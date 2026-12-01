"""Certified local common-weight E07 corner contrast and absolute exterior obstruction."""
from contextlib import redirect_stdout
from fractions import Fraction as F
from itertools import combinations
from math import factorial
from pathlib import Path
from runpy import run_path
import io
import numpy as np
with redirect_stdout(io.StringIO()):
    m=run_path(str(Path(__file__).with_name("e07_stage30_cubic_interval.py")))
build,field,solve_cert,zero_pair,gm,sl,phase=m["build"],m["field"],m["solve_cert"],m["zero_pair"],m["gm"],m["sl"],m["phase"]
AQ,XQ,Q=m["AQ"],m["XQ"],m["Q"]
e,f,sites,hop=m["e"],m["f"],m["sites"],m["hop"]
runs=m["runs"]
M=F(100,47)
ends=sorted({z for q in (e,f) for z in (q[0],hop(*q,1))})
idx=np.concatenate([np.arange(sl(z).start,sl(z).stop) for z in ends])
dim=len(idx)
assert dim==16
J=zero_pair(324,dim)
J[0][idx,np.arange(dim)]=1
base=[]
for a in (-1,1):
    D,_=build(field(0,0),a)
    G,err,_,_=solve_cert(D,J,1)
    base.append((a,D,tuple(v[idx,:] for v in G),err))
def action(U):
    ans=0
    for p in sites:
        for i,j in combinations(range(4),2):
            c=U.get((p,i),0)+U.get((hop(p,i,1),j),0)-U.get((hop(p,j,1),i),0)-U.get((p,j),0)
            ans+=4*(Q-phase(c)[0])
    return F(ans,Q)
S0=action(field(0,0))

def relative(s,t):
    if s==t==0:return F(1),F(0)
    z=F(0); er=F(0); steps=8; q=F(3,50)
    for a,D0,G,erG in base:
        D,_=build(field(s,t),a)
        E=tuple((u-v)[np.ix_(idx,idx)] for u,v in zip(D,D0))
        A=gm(E,G); Aq=AQ*XQ
        deltaE=F(8*324,Q)
        # exact max fundamental displacement <= .006*s+.007*t;
        # two opposite Wilson spin projections bound norm by 2*sum.
        normE=2*(F(6,1000)*s+F(7,1000)*t)
        deltaH=deltaE*(M+erG)+normE*erG
        assert normE*M+deltaH<q
        term=A
        for k in range(1,steps+1):
            z+=F((-1)**(k+1)*int(np.trace(term[0])),2*k*Aq**k)
            if k<steps:term=gm(term,A)
        er+=F(dim,2)*(q**(steps+1)/((steps+1)*(1-q))+deltaH/(1-q))
    z-=action(field(s,t))-S0
    er+=F(8*486,Q)
    assert abs(z)+er<1
    # rational Taylor value, with a rigorous exponential remainder.
    a=sum(z**k/factorial(k) for k in range(13))
    ae=3*(er+abs(z)**13/factorial(13))
    print("corner log physical relative weight",s,t,float(z),"cert error",float(er),
          "weight error",float(ae))
    return a,ae

coords=((0,0),(1,0),(0,1),(1,1))
signs=(1,-1,-1,1)
val=F(0); error=F(0)
for co,sg,((re,im),er) in zip(coords,signs,runs):
    w,we=relative(*co)
    val+=sg*w*im
    error+=(w+we)*er+abs(im)*we
print("equal-cell center weighted contrast / w00, center",float(val),"cert error",float(error))

rho=F(1,10**23)
log_shift=(8273+7776)*rho
assert log_shift<1
# Common r=1e-23 cap at all 324 links and every corner. w_center/w00<3,
# so bounding the four cap-interpolation errors by 3, including the
# exact actual-base Pfaffian, needs no common denominator sign premise.
cap_error=12*(41860*rho/(1-log_shift)+193*log_shift/(1-log_shift))
assert -F(134,10**15)<val-error-cap_error<val+error+cap_error<-F(133,10**15)
print("strict common-weight cap contrast (−1.34e−13,−1.33e−13) in units Haar(cap)*w00")
print("actual certified cap contrast interval",float(val-error-cap_error), float(val+error+cap_error))

# Absolute exterior lower bound relative to an upper bound on ALL local
# absolute numerator, with true oriented physical weight on the positive domain.
# Hutchinson-style broad exterior sign is intentionally not inferred.
exterior_radius=F(1,10**16)
assert abs(runs[0][0][1])-runs[0][1]-41860*exterior_radius>F(5,10**11)
assert F(1,2592)+8<9
assert 486*2*F(4,100)**2<2
big_mu=(F(21,100)*exterior_radius**3)**324
small_mu=(F(22,100)*rho**3)**324
lo=(big_mu-small_mu)*F(47,100)**486*F(5,10**11)/9
hi=4*193*F(9)**486*small_mu
assert lo > hi*10**6000
print("absolute exterior lower bound > 10^6000 times upper bound on all four cap absolute numerator")
