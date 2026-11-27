from fractions import Fraction as F
from itertools import product
import json
N=36; eta=F(1,12*N**4)
q1=(F(3,5),F(),F(),F(4,5)); q3=(F(4,5),F(),F(),F(3,5))
o=(F(1),F(),F(),F()); r=(F(),F(),F(),F(1))
i=(F(),F(1),F(),F()); j=(F(),F(),F(1),F())
u=F(1,12000); S=2*u/(1+u*u); C=(1-u*u)/(1+u*u)
h=(C,F(),F(),S); assert C*C+S*S==1
def mul(a,b):
 a0,x,y,z=a; b0,l,m,n=b
 return (a0*b0-x*l-y*m-z*n,a0*l+b0*x+y*n-z*m,
   a0*m+b0*y+z*l-x*n,a0*n+b0*z+x*m-y*l)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def axis(g):return tuple(2*v for v in g[1:])
def link(x,d,qp):
 t=x[0]%N
 if d in (1,3) and t in (1,12,13):return q1 if d==1 else q3
 if d!=2:return o
 res=(o,r,(-F(1),F(),F(),F()),inv(r))[x[1]%4]
 if t==14:return mul(qp(x) if callable(qp) else qp,res)
 if t==13:return mul(res,h if x[1]%2==0 else inv(h))
 return res
paths=lambda a,b:[
 [(a,1),(b,1),(a,-1),(b,-1)],[(b,1),(a,-1),(b,-1),(a,1)],
 [(a,-1),(b,-1),(a,1),(b,1)],[(b,-1),(a,1),(b,1),(a,-1)]]
def hol(t,x1,seq,qp):
 x=[t,x1,0,0];g=o
 for d,s in seq:
  if s<0:x[d]-=1
  v=link(x,d,qp);g=mul(g,v if s>0 else inv(v))
  if s>0:x[d]+=1
 assert x==[t,x1,0,0]
 return g
def clov(t,x,a,b,qp):
 obs=[hol(t,x,p,qp) for p in paths(a,b)]
 return tuple(sum(g[j] for g in obs)/2 for j in (1,2,3))
Mm=2-4*S*S
vary=lambda x:(i,j,(F(),F(3,5),F(4,5),F()))[(x[1]+x[2]+x[3])%3]
for qp,t,x,a,b in product((i,j,(F(),F(3,5),F(4,5),F()),vary),
                       (0,11,12,13),(0,1,2,3,35),range(4),range(4)):
 if a>=b:continue
 v=clov(t,x,a,b,qp); sign=-1 if t==13 else 1
 neutral={(0,1):sign*F(4,5),(0,3):sign*F(3,5),(1,2):Mm if t==13 else F(2),
          (0,2): (S*(-1)**x if t in (12,13) else F())}.get((a,b),F())
 assert v[2]==neutral,(t,x,a,b,v,neutral)
 if t==0 or (a,b)!=(0,2):assert v[:2]==(0,0)
g=hol(13,0,paths(0,2)[0],i); f=hol(13,0,paths(1,2)[0],i)
assert mul(g,f)!=mul(f,g) and clov(13,0,0,2,i)[0]!=0
# Exact scalar AP recurrence, neutral k=(0,0,0). The plane E2 is alternating k1=π;
# the AP inverse at k1=π is gamma0-only, so this source is Clifford orthogonal.
def yp(b,t):
 h=b+2; Z=1+h*b**35
 g=h*b**(34-t); z=b**(t-1)
 return (g-z)/(2*Z),(g+z)/(2*Z)
def A(t):return F(-1) if t==13 else F(1)
def B(t):return Mm if t==13 else F(2)
def marks(b):
 def raw(t):
  y0,y1=yp(b,t); a=A(t); m=2*B(t)
  return [4*(a+m)*y0,4*(m-a)*y1,-4*a*y1,4*a*y0]
 c1,c2,*_=raw(12)
 d0,d1,t1,t2=[(w-v)/2 for w,v in zip(raw(13),raw(11))]
 s1=d1-2*t1; s2=d0-2*t2
 return c1,c2,t1,t2,s1,s2,c1*t2-c2*t1,s2*t1-s1*t2
z=marks(F(1))
assert z[-2]==-17 and z[-1]==-16*S*S
mlo,mhi=-3*eta/4,-eta/4
assert marks(1+mlo)[-1]>0>marks(1+mhi)[-1]
# Polynomial coefficient replay and directed derivative bound on [-eta,0].
def add(a,b):
 out=dict(a)
 for k,v in b.items():out[k]=out.get(k,F())+v
 return out
def scale(a,c):return {k:c*v for k,v in a.items()}
def sub(a,b):return add(a,scale(b,-1))
def times(a,b):
 out={}
 for j,u in a.items():
  for k,v in b.items():out[j+k]=out.get(j+k,F())+u*v
 return out
def deriv(a):return {k-1:k*v for k,v in a.items() if k}
def errange(a,l,h):
 lo=hi=F()
 for k,v in a.items():
  x,y=(l**k,h**k) if v>=0 else (h**k,l**k)
  lo+=v*x;hi+=v*y
 return lo,hi
def raw_poly(t):
 g={35-t:F(1),34-t:F(2)}; z={t-1:F(1)}
 y0=scale(sub(g,z),F(1,2));y1=scale(add(g,z),F(1,2));a=A(t);m=2*B(t)
 return [scale(y0,4*(a+m)),scale(y1,4*(m-a)),scale(y1,-4*a),scale(y0,4*a)]
v0,v1,s0,s1=[scale(sub(w,v),F(1,2)) for w,v in zip(raw_poly(13),raw_poly(11))]
Pnum=sub(times(v0,s0),times(v1,s1))
Den={0:F(1),36:F(1),35:F(2)}
Dd=sub(times(deriv(Pnum),Den),scale(times(Pnum,deriv(Den)),2))
dl,dh=errange(Dd,1-eta,F(1)); zl,zh=errange(Den,1-eta,F(1))
assert dh<0 and zl>0
dp=(dl/zl**3,dh/zh**3)
assert dp[0]>-21 and dp[1]<-19
l,h0=mlo,mhi
for _ in range(24):
 m=(l+h0)/2
 if marks(1+m)[-1]>0:l=m
 else:h0=m
rows={str(m):dict(D=float(marks(1+m)[-2]), P=float(marks(1+m)[-1]))
      for m in (-eta,mlo,mhi,F())}
print(json.dumps(dict(real_transverse_marked_F02=True,independent_transverse_normalizer_marked_angles=36**3,same_based_holonomies_noncommuting=True,
 rows=rows,negative_root_bracket_display=[float(l),float(h0)],
 P_derivative_interval_display=list(map(float,dp)),ambient_claim=False),indent=2))
