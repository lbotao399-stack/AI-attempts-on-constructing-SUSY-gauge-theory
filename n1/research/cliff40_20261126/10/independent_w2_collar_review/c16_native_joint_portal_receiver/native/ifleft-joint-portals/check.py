from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
import json
custody_pre=Path('ifleft-right-island-custody/check.py')
s=custody_pre.read_text()
exec(s[:s.index('I=[(')])
from fractions import Fraction as Q
from math import factorial as fac
lp=Path('ifleft-left-portal-supplier/receipt.json');rp=Path('ifleft-right-portal-supplier/receipt.json')
LL=json.loads(lp.read_text());RR=json.loads(rp.read_text())
assert LL['values'][0]['arguments']==RR['pin']+RR['outside']
p1=tuple(map(Q,RR['pin']));b=tuple(map(Q,RR['outside']))
assert all(sum(x*x for x in p)==1 for p in [p1,b])
xL=(6,3,4,2);xR=(5,4,3,3);qL=(7,3,4,1);qR=(5,5,2,3)
EL=set(nb(xL))&Y;ER=set(nb(xR))&Yr
yM=(4,3,4,3)
assert len(EL)==4 and len(ER)==5 and not (EL&ER)
assert xR not in nb(xL) and yM not in EL|ER and set(nb(yM))&(L|P|R)=={p}
assert co(yM,p)==(1,-1) and mm([co(yM,x)for x in nb(yM) if x!=p])==[3,0,0]
le=(8,3,4,1);re=(5,6,2,3);gL=(8,3,4,2);gR=(5,6,3,3)
assert gL in {x for f,x,S in effective} and gR in QR and gR!=xR
for e,a0,b0 in [(le,qL,gL),(re,qR,gR)]:
 assert e not in EL|ER|{yM} and set(nb(e))&(L|P|R)=={a0,b0}
 assert len(nb(e))==8 and all(co(e,x)==(1,0)for x in nb(e))
assert any(co(gR,z)[1]for z in nb(gR))
def ff(q,j):
 def t(n):return Q(fac(n),fac(n-j))*q**(n-j)/Q(4**n*fac(n)*fac(n+1))
 l=sum(t(n)for n in range(j,41))
 assert 0<=q<=64 and q/Q(4*(42-j)*43)<Q(1,2)
 return l,l+2*t(41)
def rat(y):return [str(-Q(up(-y[0]))),up(y[1])]
def itr(x):return [tuple(map(Q,y))for y in x]
def plus(*m0):
 z=(Q(0),Q(0))
 for t in m0:z=a(z,t)
 return z
def imul(j,z):
 a0,k,s,t=j;b0,h,r,u=z
 return m(a0,b0),plus(m(k,b0),m(a0,h)),plus(m(s,b0),m(a0,r)),plus(m(t,b0),m(s,h),m(k,r),m(a0,u))
L=itr(LL['values'][0]['jets']);R0=itr(RR['scaled_raw'])
assert L[2]==L[3]==(0,0)
g=10+6*p1[0];gs=6*p1[3];fs,fp,fpp=[ff(g,j)for j in range(3)]
H=(fs,scalar(fp,2*g),scalar(fp,gs),scalar(a(fp,scalar(fpp,g)),2*gs))
U=imul(L,H);joint=imul(U,R0)
lkrS=m(U[1],R0[2]);lSrK=m(U[2],R0[1])
assert lkrS[0]>0 and lSrK[0]>0 and lSrK[0]>lkrS[1]
normal=[d(joint[i],joint[0])for i in range(1,4)]
B,A,m0=normal;D=sub(m0,m(A,B))
# With x_R coupled by an additional genuine phase-free y to marked x_R2,
# and left q to gL, the remaining conditional owner cannot be omitted.
# Compare the exact residual nonfactor odds in cap-aligned and anti-aligned directions at
# fixed q radial and cap real component. Both g states strictly within their native caps.
def residual(q,delta):
 x=Q(delta);u=(1-x*x)/(1+x*x);v=2*x/(1+x*x)
 z=[ff((6+q[0]+u)**2+(q[1]+ss*v)**2,0) for ss in (1,-1)]
 return d(z[0],z[1])
q=(Q(3,5),Q(4,5))
for t,r in ((Q(1,100000),Q(1,25000)),(Q(1,1000),Q(1,250))):
 assert 4*t*t/(1+t*t)<r*r
lr=residual(q,Q(1,100000));rr=residual(q,Q(1,1000))
assert lr[0]>1 and rr[0]>1
out=dict(scope='native two portals with fixed common p1/qL/qR and true fixed-p1 marked even; remaining boundary not integrated; scale e^3 times right cap Haar mass',joint_scaled_raw=list(map(rat,joint)),joint_B_A_D=list(map(rat,[B,A,D])),nonzero_cross_terms_scaled=[rat(lkrS),rat(lSrK)],actual_residual_left_and_right_weight_odds=[rat(lr),rat(rr)],remaining_left_contact=[le,gL],remaining_right_marked_contact=[re,gR],complete_island_sign=False,sha={str(x.relative_to(Path.cwd())if x.is_absolute()else x):sha256(x.read_bytes()).hexdigest()for x in [Path(__file__),lp,rp,custody_pre,Path('native48_orbit_shell_sixth_halves.json')]})
print(json.dumps(out,indent=2))
