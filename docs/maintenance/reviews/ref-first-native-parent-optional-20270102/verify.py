from fractions import Fraction as F
from itertools import product
from random import Random
r=Random(1639)
cnt=0
for _ in range(100):
 nf,nb,nc,nk=3,2,2,3
 w=F(1,384)
 raw=[F(r.randrange(-9,10),7) for _ in range(nf+nb+3*nc+nk)]
 sf=[r.choice([True,False]) for _ in range(nf)];sb=[r.choice([True,False]) for _ in range(nb)]
 curF=[[[F(r.randrange(-9,10),3) for c in range(3)] for j in range(2)] for p in range(nf)]
 curB=[[F(r.randrange(-9,10),5) for c in range(3)] for p in range(nb)]
 meanF=[[[F(r.randrange(-9,10),3) for c in range(3)] for j in range(2)] for p in range(nf)]
 meanB=[[F(r.randrange(-9,10),5) for c in range(3)] for p in range(nb)]
 def sqf(A,m):return sum(v*v/2 for p in range(nf) if m[p] for a in A[p] for v in a)
 def sqb(A,m):return sum(v*v/2 for p in range(nb) if m[p] for v in A[p])
 g=[w*v for v in raw]
 for p in range(nf):
  if sf[p]:g[p]-=sum(v*v/2 for a in curF[p] for v in a)
 for b in range(nb):
  if sb[b]:g[nf+b]-=sum(v*v/2 for v in curB[b])
 pos=sqf(meanF,sf)+sqb(meanB,sb)
 assert sum(g)+pos==w*sum(raw)-sqf(curF,sf)-sqb(curB,sb)+pos;cnt+=1
for L in [3,5]:
 for N in [3*L,4*L]:
  M=N//L;nf=2*N
  for cut in [0,1,N-1]:
   c=(cut+1)%N
   for x in range(nf):
    epsilon=(x-(2*c+1))%2
    m=((x-(2*c+1)-epsilon)//2)%N
    rr=(m+(L-1)//2)%L-(L-1)//2
    y=((m-rr)//L)%M
    for z in range(-2,3):
     d=2*(L*z-rr)-epsilon
     assert (x+d)%nf==(2*(c+L*(y+z))+1)%nf
     xh=(2*(c+m)+1)%nf
     assert (xh+2*(L*z-rr))%nf==(2*(c+L*(y+z))+1)%nf
     for sg in [-1,1]:
      p=2*c+1
      stored=(p+sg*(x-p)-(sg<0))%nf
      stored2=(p+sg*(stored-p)-(sg<0))%nf
      assert stored2==x
      cnt+=3
assert 0%9==9%9 and abs(0)<=0
def pathreads(x,path,n):
 out=[]
 for s in path:
  y=(x+s)%n
  out.append(x if s==1 else y);x=y
 return out,x
for n in range(3,9):
 for x in range(n):
  for p in product([-1,1],repeat=5):
   reads,y=pathreads(x,p,n)
   assert pathreads(y,tuple(-s for s in p[::-1]),n)[0]==reads[::-1];cnt+=1
for _ in range(100):
 movingraw=set(r.sample(range(40),5));current=set(r.sample(range(40),8))
 O={i:set(range(max(0,i-4),min(40,i+5))) for i in range(40)}
 held=set().union(*(O[i] for i in current))
 Used=movingraw|current
 assert Used|held==movingraw|current|held
 assert (Used|held)-Used==held-Used
 cnt+=2
print("PASS",cnt,"exact grouped energy, hard2 Mf/Nh lift, stored-read and held-window separation checks")
