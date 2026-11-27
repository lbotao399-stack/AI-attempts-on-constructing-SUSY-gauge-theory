from fractions import Fraction as F
from itertools import product
N=36
one=(1,0,0,0);i=(0,1,0,0);k=(0,0,0,1)
def qmul(a,b):
 t,x,y,z=a;u,v,w,h=b
 return (t*u-x*v-y*w-z*h,t*v+x*u+y*h-z*w,t*w-x*h+y*u+z*v,t*h+x*w-y*v+z*u)
def inv(a):return a[0],-a[1],-a[2],-a[3]
powers=[one,k,qmul(k,k),inv(k)]
def link(x,j):
 t,x1,_,_=x;t%=N
 if j==0:return i if t==N-1 else one
 if j==2:return powers[x1%4]
 if j==3:return k if t in (1,12) else one
 return one
def path(x,seq):
 x=list(x);p=one
 for d,z in seq:
  if z<0:x[d]-=1
  q=link(x,d);p=qmul(p,q if z>0 else inv(q))
  if z>0:x[d]+=1
 return p
def clov(x):
 out={}
 for a in range(4):
  for b in range(a+1,4):
   ps=(( (a,1),(b,1),(a,-1),(b,-1)),((b,1),(a,-1),(b,-1),(a,1)),((a,-1),(b,-1),(a,1),(b,1)),((b,-1),(a,1),(b,1),(a,-1)))
   q=[path(x,p) for p in ps];assert all(not t[1] and not t[2] for t in q)
   c=F(sum(t[3] for t in q),2)
   if c:out[a,b]=c
 return out
def gt(x,y):
 return x^y,(-1)**sum(bool(x&(1<<i))*bool(y&(1<<j)) for i in range(4) for j in range(i))
def trace(*ops):
 p,s=0,4
 for q in ops:
  p,k=gt(p,q);s*=k
 return s if p==0 else 0
def deck(t,kind):
 out=[]
 for (a,b),v in clov((t,0,0,0)).items():
  z=(1<<a)|(1<<b)
  if kind=='c':out.append((z,v))
  elif (kind=='tau')==(a==0):
   w,s=gt(1,z);out.append((w,s*v))
 return out
for t in (0,11,12,13):
 assert all(clov((t,x,0,0))==clov((t,0,0,0)) for x in range(N))
 print(t,clov((t,0,0,0)))
def marks(m):
 a=1+m
 def b(t,k,i):
  gp=a**(N-t-1)/(a**N-1);gn=a**(t-1)/(a**N-1)
  G=((0,(gp+gn)/2),(1,(gp-gn)/2))
  return -sum(trace(i,h,j,z)*p*r*w for h,p in deck(t,k) for j,r in G for z,w in deck(0,'c'))
 c1,c2=[b(12,'c',i) for i in (0,1)]
 t1,t2=[(b(13,'tau',i)-b(11,'tau',i))/2 for i in (1,0)]
 r1,r2=[(b(13,'r',i)-b(11,'r',i))/2 for i in (1,0)]
 return c1,c2,t1,t2,r1,r2,t1*r2-t2*r1,c1*t2-c2*t1
for m in (-F(1,20155392),F(1,20155392),F(1,10**8)):
 vals=marks(m)
 print('m',str(m),'marks',*[float(t) for t in vals],'mP mD',float(m*vals[-2]),float(m*vals[-1]))
# Terms independent of arbitrary Cartan links U3 at t=20,21; source and sink leaves never reach there.
for t in (0,11,12,13):
 assert {((t+d)%N) for d in (-1,0,1)}.isdisjoint({20,21})
for x in range(36):
 for t in (0,12,35):
  z=(t,x,0,0)
  assert path(z,((1,1),(2,1),(1,-1),(2,-1)))==k
# Laurent data G_S = 1/(Nm)+O(1), G_T=(N−2t)/(2N)+O(m).
def asym(t,kind,i,which):
 gs,gt=(F(1,N),0) if which=='res' else (0,F(N-2*t,2*N))
 return -sum(trace(i,h,j,z)*p*r*w for h,p in deck(t,kind) for j,r in ((0,gs),(1,gt)) for z,w in deck(0,'c'))
def dt(kind,i,which):return (asym(13,kind,i,which)-asym(11,kind,i,which))/2
c1r, c2v=asym(12,'c',0,'res'),asym(12,'c',1,'val')
t1r, t2v=dt('tau',1,'res'),dt('tau',0,'val')
r1r, r2v=dt('r',1,'res'),dt('r',0,'val')
assert r1r==dt('tau',0,'res')==dt('r',0,'res')==asym(12,'c',1,'res')==0
pr,dr=t1r*r2v-t2v*r1r,c1r*t2v-c2v*t1r
assert pr==F(4,81) and dr==F(16,27)
print('exact residues',pr,dr,'realistic full native zero mode / no mass-root inference')
for s in (-1,1):
 vals=marks(F(s,20155392))
 assert F(995327)<s*vals[-2]<F(995329)
 assert F(11943934)<s*vals[-1]<F(11943938)
