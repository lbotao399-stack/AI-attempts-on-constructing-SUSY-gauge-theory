from fractions import Fraction as F
from pathlib import Path
import hashlib,json
p=Path(__file__).parent
pins={'check36.py':'0ee13ce804e15f07af3dca16a703032b708f8e175a85fbde90b8426f03fd06b1',
      'compact_ward_root.md':'30c660d449399a152378a47e540893f78cef1e4fcf55fe7f5ec86e0edd699e62'}
for a,h in pins.items(): assert hashlib.sha256((p/a).read_bytes()).hexdigest()==h
# Import only the helpers/boundary/geometry from the audited file and validate its four sources.
exec(compile((p/'check36.py').read_text().split('t=12\n',1)[0],'check36-helpers','exec'))
ONE=(F(1),F(0)); q=(F(3,5),F(4,5))
def qmul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def qi(a): return (a[0],-a[1])
assert qmul(q,qi(q))==ONE and qmul(q,q)!=ONE
def link(x,mu): return q if mu==1 and x[0]%n in (1,12,13) else ONE
def path(t,dirs):
 x=[t,0,0,0]; prod=ONE
 for mu,s in dirs:
  if s<0: x[mu]-=1
  u=link(x,mu)
  prod=qmul(prod,u if s>0 else qi(u))
  if s>0: x[mu]+=1
 assert x==[t,0,0,0]
 return prod
def leaves(t,a,b):
 return [path(t,steps) for steps in [[(a,1),(b,1),(a,-1),(b,-1)],
 [(b,1),(a,-1),(b,-1),(a,1)],[(a,-1),(b,-1),(a,1),(b,1)],
 [(b,-1),(a,1),(b,1),(a,-1)]]]
def clov3(t,a,b): return sum(u[1] for u in leaves(t,a,b))/2
for t in range(n):
 for a in range(4):
  for b in range(a+1,4):
   if (a,b)!=(0,1): assert clov3(t,a,b)==0
assert [clov3(t,0,1) for t in (0,11,12,13)]==[F(4,5),F(4,5),F(4,5),F(-4,5)]
act=n**3*sum(1-path(t,[(0,1),(1,1),(0,-1),(1,-1)])[0] for t in range(n))
assert act==F(8,5)*n**3
I=eye(2); g0=[[F(1),F(0)],[F(0),F(-1)]]; g1=[[F(0),F(1)],[F(1),F(0)]]
sig=mul(g0,g1)
assert mul(sig,g0)==sc(g1,-1)
def bare_spin(Ap,t): return [[Ap[t][0],F(0)],[F(0),Ap[0][t]]]
def marked(Ap,t,kind):
 # Each 2x2 gamma restriction occurs twice in the 4-component Majorana spin trace.
 sink={'c':sig,'tau':g1,'s':sc(g1,-1)}[kind]
 tmp=mul(mul(sink,bare_spin(Ap,t)),sig)
 return [-2*clov3(t,0,1)*clov3(0,0,1)*sum(z[i][i] for i in range(2)) for z in (tmp,mul(g0,tmp))]
def all_marks(Ap):
 out=marked(Ap,12,'c')
 for kind in ('tau','s'):
  out.extend((a-b)/2 for a,b in zip(marked(Ap,13,kind),marked(Ap,11,kind)))
 return out
out=[]
for m in (F(-1,12*vf),F(0)):
 assert m+F(2,n*n)>0 # Re D uses U0=I, AP minimum 1-cos(pi/N)>=2/N^2.
 Dp=add(sc(eye(n),1+m),tr(T),-1)
 G=inv(add(Dp,J))
 H=add(sc(eye(k),3),mul(mul(B,G),tr(B)),-1)
 E=mul(mul(mul(G,tr(B)),inv(H)),mul(B,G))
 W=inv(Dp)
 assert W==add(G,E)
 orig,C,X=map(all_marks,(W,G,E))
 assert orig==[a+b for a,b in zip(C,X)]
 c1,c2,tau1,tau2,s1,s2=orig
 den=c1*tau2-c2*tau1
 num=s2*tau1-s1*tau2
 assert c2 and (tau1 or tau2) and num==0
 out.append(dict(m=str(m),bare_W_realpart_lower=str(m+F(2,n*n)),
  physical_marks_exact=[str(x) for x in orig],quadratic_source_contact_exact=[str(x) for x in C],
  coarse_exchange_exact=[str(x) for x in X],conditional_D_exact=str(den),
  conditional_B_exact=str(num),conditional_D_approx=float(den),physical_marks_approx=[float(x) for x in orig]))
assert all(F(x["conditional_D_exact"])>F(8,5) for x in out)
assert [F(x) for x in out[1]["physical_marks_exact"]]==[0,F(-32,25),F(32,25),0,F(-32,25),0]
assert any(F(x) for x in out[0]["quadratic_source_contact_exact"]) and not any(F(x) for x in out[1]["quadratic_source_contact_exact"])
assert any(F(x) for x in out[1]["coarse_exchange_exact"])
assert F(out[1]["conditional_D_exact"])==F(1024,625)
print(json.dumps(dict(scope='genuine full-chi fixed-field spatial sum, neutral color exact; no ensemble',pins=pins,
 quaternion=[str(x) for x in q],tag='U1 at t=1,12,13 only',action_Sg=str(act),
 sites=n**4,measure='one fixed exact SU2 link field, no integration',
 channels=['c1','c2','tau1','tau2','s1','s2'],endpoints=out),indent=2))
