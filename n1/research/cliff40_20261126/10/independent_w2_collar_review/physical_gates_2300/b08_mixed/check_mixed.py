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
r=(F(0),F(1))
powers=(ONE,r,qmul(r,r),qi(r))
assert n%4==0 and qmul(powers[-1],r)==ONE
def link(x,mu):
 if mu==1 and x[0]%n in (1,12,13): return q
 if mu==2: return powers[x[1]%4]
 return ONE
def path(t,dirs,x1=0):
 x=[t,x1,0,0]; prod=ONE
 for mu,s in dirs:
  if s<0: x[mu]-=1
  u=link(x,mu)
  prod=qmul(prod,u if s>0 else qi(u))
  if s>0: x[mu]+=1
 assert x==[t,x1,0,0]
 return prod
def leaves(t,a,b,x1=0):
 return [path(t,steps,x1) for steps in [[(a,1),(b,1),(a,-1),(b,-1)],
 [(b,1),(a,-1),(b,-1),(a,1)],[(a,-1),(b,-1),(a,1),(b,1)],
 [(b,-1),(a,1),(b,1),(a,-1)]]]
def clov3(t,a,b,x1=0): return sum(u[1] for u in leaves(t,a,b,x1))/2
for t in range(n):
 for x1 in (0,1,2,3,35):
  for a in range(4):
   for b in range(a+1,4):
    expected=clov3(t,0,1) if (a,b)==(0,1) else (2 if (a,b)==(1,2) else 0)
    assert clov3(t,a,b,x1)==expected
assert [clov3(t,0,1) for t in (0,11,12,13)]==[F(4,5),F(4,5),F(4,5),F(-4,5)]
act=n**4+F(8,5)*n**3
# Canonical Clifford monomial bit positions (0,1,2,3), each gamma squared I.
def gm(a,b):
 swaps=sum(1 for i in range(4) for j in range(i) if (a>>i)&(b>>j)&1)
 return (a^b,(-1)**swaps)
def gp(seq):
 a,k=0,1
 for b in seq:
  a,l=gm(a,b);k*=l
 return a,k
assert gp([3,1])==(2,-1) and gp([6,1])==(7,1)
def marked(Ap,t,kind):
 # D^-1 = y0 I + y1 gamma0 in the neutral p_space=0 sector.
 plus,minus=Ap[t][0],Ap[0][t]
 Y=((0,(plus+minus)/2),(1,(plus-minus)/2))
 ef=clov3(t,0,1); bf=F(2)
 sink={'c':[(3,ef),(6,bf)],'tau':[(2,ef)],'s':[(2,-ef),(7,bf)]}[kind]
 probe=((3,F(4,5)),(6,F(2)))
 result=[]
 for Gproj in (0,1):
  val=0
  for a,x in sink:
   for b,y in Y:
    for c,z in probe:
     w,sgn=gp([Gproj,a,b,c])
     if w==0: val-=4*sgn*x*y*z
  result.append(val)
 return result
def all_marks(Ap):
 out=marked(Ap,12,'c')
 for kind in ('tau','s'):
  out.extend((a-b)/2 for a,b in zip(marked(Ap,13,kind),marked(Ap,11,kind)))
 return out
out=[]
for m in (F(-1,12*vf),F(0),F(1,12*vf)):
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
 a=1+m
 poly=2*F(2)**2*F(4,5)**2*(a**44-a**48-a**24+a**20)/(1+a**36)**2
 assert poly==num==2*F(2)**2*F(4,5)**2*a**20*(1-a**4)*(1+a**24)/(1+a**36)**2
 assert c2>0 and tau1>0 and c1*tau2<=0 and den<0
 if m<0:
  assert F(5,10**7)<num<F(6,10**7)
  assert any(C)
 elif m>0:
  assert F(-6,10**7)<num<F(-5,10**7) and any(C)
 else:
  assert orig==[0,F(168,25),F(32,25),0,F(-32,25),0]
  assert den==F(-5376,625) and not any(C)
 out.append(dict(m=str(m),bare_W_realpart_lower=str(m+F(2,n*n)),
  physical_marks_exact=[str(x) for x in orig],quadratic_source_contact_exact=[str(x) for x in C],
  coarse_exchange_exact=[str(x) for x in X],conditional_D_exact=str(den),
  conditional_B_exact=str(num),closed_form_B_exact=str(poly),conditional_B_approx=float(num),conditional_D_approx=float(den),physical_marks_approx=[float(x) for x in orig]))
assert F(out[0]["conditional_B_exact"])>0==F(out[1]["conditional_B_exact"])>F(out[2]["conditional_B_exact"])
assert all(F(x["conditional_D_exact"])!=0 for x in out)
print(json.dumps(dict(scope='genuine full-chi fixed-field spatial sum with electric plus periodic magnetic clover, neutral color; no ensemble',
 pins=pins,tag='U1=q at t=1,12,13; U2=r^x1 at all sites; r=-i sigma3',action_Sg=str(act),
 B_prime_at_zero=str(2*F(2)**2*F(4,5)**2*(44-48-24+20)/4),sites=n**4,measure='one fixed exact SU2 link field, no integration',
 channels=['c1','c2','tau1','tau2','s1','s2'],endpoints=out),indent=2))
