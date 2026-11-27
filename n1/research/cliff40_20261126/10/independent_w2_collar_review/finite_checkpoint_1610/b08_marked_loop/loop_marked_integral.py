from fractions import Fraction as F
from math import isqrt, factorial
import json,sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 32
assert N in (16,32,64,128)
S=2**20
def ce(x,y):return -(-x//y)
def add(x,y):return x[0]+y[0],x[1]+y[1]
def mul(x,y):
 a=(x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]);return min(a)//S,ce(max(a),S)
def scl(x,k):return (k*x[0],k*x[1]) if k>=0 else (k*x[1],k*x[0])
def sq(x):
 a,b=x;m=0 if a<=0<=b else min(a*a,b*b);M=max(a*a,b*b)
 return m//S,ce(M,S)
def sqrt(x):
 assert x[0]>=0
 return isqrt(x[0]*S),isqrt(x[1]*S)+1
def div(x,k):return x[0]//k,ce(x[1],k)
def expB(x,d=480):
 a=F(1);t=a
 for n in range(1,d+1):a*=F(x,n);t+=a
 a*=F(x,d+1)
 return t,t+a/(1-F(x,d+2))
def radB(u,d=150):
 a=F(1);t=a
 for n in range(1,d+1):a*=F(u,n*(n+1));t+=a
 a*=F(u,(d+1)*(d+2))
 return t,t+a/(1-F(u,(d+2)*(d+3)))
def intB(fn,x):
 a,b=fn(x); return int(a*S),ce(b.numerator*S,b.denominator)
Z=[intB(radB,x) for x in range(580)]
E=[intB(expB,x) for x in range(129)]
axes=[((2*i-N)*S//N,(2*(i+1)-N)*S//N) for i in range(N)]
ts=[sq(x) for x in axes]
v=[add((S,S),scl(a,-1)) for a in ts]
D=[sqrt(x) for x in v]
R=[add(scl(a,4),(-S,-S)) for a in ts]
W=[add(scl(a,6),(-2*S,-2*S)) for a in ts]
def enclosing(lut,ab):
 lo=max(0,ab[0]//S); hi=min(len(lut)-1,ce(ab[1],S))
 assert hi<len(lut) and ab[1]>=0
 return lut[lo][0],lut[hi][1]
Sums=[[[0,0],[0,0]] for _ in range(2)]
for i,a in enumerate(axes):
 for j,b in enumerate(axes):
  diag=mul(a,b); lens=mul(D[i],D[j]); h=add((64*S,64*S),scl(add(a,b),32)); H=enclosing(E,h)
  rad=add((288*S,288*S),scl(add(a,b),128))
  radn=add((288*S,288*S),scl(add(scl(a,-1),b),128))
  cg=div(mul(R[i],R[j]),9); cv=mul(v[i],v[j])
  for k,c in enumerate(axes):
   dot=add(diag,mul(lens,c)); up=enclosing(Z,add(rad,scl(dot,32))); um=enclosing(Z,add(radn,scl(dot,-32)))
   mark=add(cg,div(scl(mul(cv,W[k]),4),45))
   for bun,p in enumerate((up,um)):
    # Keep exact integer scale powers here, no relative floats.
    wlo=lens[0]*H[0]*up[0]*p[0];whi=lens[1]*H[1]*up[1]*p[1]
    A=Sums[bun];A[0][0]+=wlo;A[0][1]+=whi
    z=[x*y for x in (wlo,whi) for y in mark]
    A[1][0]+=min(z); A[1][1]+=max(z)
# Scalar/relative weight density constant is 2/pi², boxes length (2/N)^3.
def atanB(x,n):
 a=sum(((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n)),F(0));b=a+(-1)**n*x**(2*n+1)/(2*n+1);return min(a,b),max(a,b)
l,h=atanB(F(1,5),24);k,v0=atanB(F(1,239),12)
piL,piU=16*l-4*v0,16*h-4*k
f,g=expB(224)
cLo=F(2)*F(2,N)**3/piU**2/g;cHi=F(2)*F(2,N)**3/piL**2/f
out=[]; exact=[]
for norm,mark in Sums:
 zlo=F(norm[0],S**4)*cLo;zhi=F(norm[1],S**4)*cHi
 alo=F(mark[0],S**5)*min(cLo,cHi) if mark[0]>=0 else F(mark[0],S**5)*max(cLo,cHi)
 ahi=F(mark[1],S**5)*(cHi if mark[1]>=0 else cLo)
 exact.append((zlo,zhi,alo,ahi))
 out.append(dict(norm_exact_positive=zlo>0,unorm_D=(float(zlo),float(zhi)),marked_exact_positive=alo>0,unorm_mark=(float(alo),float(ahi))))
assert exact[0][2] > 5000*exact[1][3]
print(json.dumps(dict(N=N,unfrustrated=out[0],frustrated=out[1],exact_mark_ratio_lower='5000',
 scope='exact rational cell sums; floats only displayed endpoints, no full Ward claim'),indent=2))
assert all(row['marked_exact_positive'] for row in out)
