from fractions import Fraction as F
import json
def k(r,t):return (r**t+r**(18-t))/(1+r**18)
def vec(r):return [k(r,6),k(r,4)]
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def sub(a,b):return [x-y for x,y in zip(a,b)]
ra, rb, rc, rd=map(F,('0.98','0.1','1','0.5'))
a,b,c,d=map(vec,(ra,rb,rc,rd))
u,v,e=sub(b,a),sub(d,c),sub(c,a)
A=det(e,v)/det(u,v); B=det(e,u)/det(u,v)
assert 0<A<1 and 0<B<1
caseA=[(ra,1-A),(rb,A)]
caseB=[(rc,1-B),(rd,B)]
U0=F(1,1024)
def U(p,t):return U0*sum(w*k(r,t) for r,w in p)
assert all(U(caseA,t)==U(caseB,t) for t in (0,4,6))
assert U(caseA,5)!=U(caseB,5)
Z=4+sum(r**18 for r in (ra,rb,rc,rd))
for ps in [caseA,caseB]:
 assert all(0<=2*Z*U0*w/(1+r**18)<1 for r,w in ps)
def out(ps):return sum(w*k(r,6) for r,w in ps if r<F('.99'))/sum(w*k(r,6) for r,w in ps)
assert out(caseA)==1 and out(caseB)<F('.002')
r0=F('.99')
kap4=k(r0,4)/k(r0,6)-1
kap5=k(r0,5)/k(r0,6)-1
def three(ps):
 mu=U(ps,5)/U(ps,6)-1; nu=U(ps,4)/U(ps,6)-1
 assert nu>=2*mu+mu**2
 return max(F(0),mu-kap5)**2/(nu-2*(1+kap5)*mu+kap5**2)
for ps in (caseA,caseB):assert 0<=three(ps)<=out(ps)
assert three([(F('.450468627088827'),F(1))])>F('.5')
print(json.dumps(dict(shared_Z=float(Z),source_norm_under_1=True,common_t0_t4_t6=list(map(float,[U(caseA,t) for t in (0,4,6)])),t5=[float(U(ps,5)) for ps in (caseA,caseB)],true_outside_fractions=list(map(float,[out(caseA),out(caseB)])),three_trace_lower_example=list(map(float,[three(caseA),three(caseB)])),kappa_t4=float(kap4),kappa_t5=float(kap5),three_trace_lower_kinetic_control_not_thermal=float(three([(F('.450468627088827'),F(1))]))),indent=2))
