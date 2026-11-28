from fractions import Fraction as F
from math import factorial
from itertools import permutations,product
from pathlib import Path
from hashlib import sha256
import json,argparse
ap=argparse.ArgumentParser();ap.add_argument('mask',type=Path);ap.add_argument('mass',type=Path);ap.add_argument('--moment-input',type=Path);opts=ap.parse_args()
def load(p,h):
 b=p.read_bytes();assert sha256(b).hexdigest()==h;return json.loads(b)
M=load(opts.mask,'462c967c5db70c6daccba2cb2f6a551d77865725911a022b55a0c7c98d66638b');R=load(opts.mass,'94e07680ec39810bf57b57ad497dc908e027487f43c14d24c10d0af580f86cb3')
assert M['original_selected_center']==1026 and R['one_native_Pf_link_max_SU2_spin']==2
def rf(x,n):
 y=F(1)
 for i in range(n):y*=x+i
 return y
def m0(n,b):return rf(F(1,2),n)*rf(F(3,2),b)/rf(F(2),n+b)
def moment(t,a,b):
 assert 0<=t<=48 and a+2*b<=5
 lo=F(0)
 for j in range(a%2,201,2):lo+=t**j/F(factorial(j))*m0((a+j)//2,b)
 k=201 if a%2 else 202
 first=t**k/F(factorial(k))*m0((a+k)//2,b)
 return lo,lo+first/(1-t*t/F((k+1)*(k+2)))
def rb(a):
 N=2**192
 return (F(a[0].numerator*N//a[0].denominator,N),-F((-a[1].numerator)*N//a[1].denominator,N))
def af(x):return (F(x),F(x))
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def neg(x):return (-x[1],-x[0])
def mul(x,y):
 z=[a*b for a in x for b in y];return min(z),max(z)
def div(x,y):
 assert y[0]*y[1]>0
 return mul(x,(1/y[1],1/y[0]))
def det(A):
 r=af(0)
 for p in permutations(range(3)):
  s=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
  z=af(s)
  for i in range(3):z=mul(z,A[i][p[i]])
  r=add(r,z)
 return r
def root_and_weight(t):
 mm=[rb(div(moment(t,k,0),moment(t,0,0))) for k in range(6)];mm[0]=af(1)
 G=[[mm[i+j] for j in range(3)] for i in range(3)]; d=det(G)
 assert d[0]>0
 c=[div(det([[neg(mm[3+i]) if j==r else G[i][j] for j in range(3)] for i in range(3)]),d) for r in range(3)]
 def sign(x):
  y=add(mul(add(mul(add(af(x),c[2]),af(x)),c[1]),af(x)),c[0])
  return 1 if y[0]>0 else -1 if y[1]<0 else 0
 roots=[];last=F(-1);sg=sign(last)
 for i in range(1,2001):
  z=F(-1)+F(i,1000);s=sign(z)
  if s==0:continue
  if s!=sg:
   u,v=last,z
   for k in range(31):
    x=(u+v)/2;a=sign(x)
    if a==0:break
    if a==sg:u=x
    else:v=x
   roots.append((u,v))
  last=z;sg=s
 assert len(roots)==3
 W=[]
 for i in range(3):
  x=roots[i];y,z=[roots[j] for j in range(3) if j!=i]
  w=div(add(add(mm[2],neg(mul(mm[1],add(y,z)))),mul(y,z)),mul(add(x,neg(y)),add(x,neg(z))))
  assert w[0]>0 and w[1]-w[0]<F(1,10**7)
  W.append(w)
 en=af(0)
 for w in W:en=add(en,w)
 assert en[0]<=1<=en[1]
 return roots,W
# Icosahedral S² design, exact Q(phi), phi²=phi+1.
def q(x):return F(x),F(0)
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def mm(x,y):
 a,b=x;c,d=y;return a*c+b*d,a*d+b*c+b*d
def power(x,n):
 a=q(1)
 for i in range(n):a=mm(a,x)
 return a
base=[q(0),q(1),(F(0),F(1))]
dsgn=[]
for j in range(3):
 for s,t in product([-1,1],repeat=2):
  a=(base[0],mm(q(s),base[1]),mm(q(t),base[2]))
  dsgn.append(tuple(a[(i+j)%3] for i in range(3)))
def od(n):
 p=1
 for i in range(1,n+1,2):p*=i
 return p
def angular(b):
 if any(k%2 for k in b):return F(0)
 B=sum(b)//2;return F(od(b[0]-1)*od(b[1]-1)*od(b[2]-1),od(2*B+1))
# Oriented port sign sanity on a literal skew 2x2 update: Pf([[K,I],[-I,U]]) is minus (1+u/a).
aa=F(3);uu=F(2);assert -((-1/aa)*uu-1)==(aa+uu)/aa
if opts.moment_input:
  fixture=json.loads(opts.moment_input.read_text())
  # t two exact endpoints; terms are [four exponents, signed coefficient endpoints].
  tlo,thi=map(F,fixture['t']);assert 0<=tlo<=thi<=48
  z=af(0)
  for indexes,c in fixture['terms']:
    assert len(indexes)==4 and all(type(k) is int and k>=0 for k in indexes) and sum(indexes)<=5
    j,*b=indexes; g=angular(b);alpha=tuple(map(F,c));assert len(alpha)==2 and alpha[0]<=alpha[1]
    if g:
      v=(moment(tlo,j,sum(b)//2)[0],moment(thi,j,sum(b)//2)[1]);z=add(z,mul(alpha,mul(af(g),v)))
  mass=(moment(tlo,0,0)[0],moment(thi,0,0)[1]);normal=div(z,mass)
  print(json.dumps(dict(unnormalized=list(map(str,rb(z))),normalized=list(map(str,rb(normal))))))
  raise SystemExit
cnt=0
for b in product(range(6),repeat=3):
 if sum(b)>5:continue
 cnt+=1;num=q(0)
 for row in dsgn:num=plus(num,mm(mm(power(row[0],b[0]),power(row[1],b[1])),power(row[2],b[2])))
 if any(k%2 for k in b):assert num==q(0)
 else:assert num==mm(q(12*angular(b)),power((F(2),F(1)),sum(b)//2))
assert cnt==56 and len(dsgn)==12
# Full original S3 cubature moments at true zero-staple with ordinary positive Gauss weights.
assert moment(F(0),2,0)==af(F(1,4)) and moment(F(0),4,0)==af(F(1,8))
assert len([1 for a,b,c,d in product(range(6),repeat=4) if a+b+c+d<=5])==126
G,W=root_and_weight(F(48))
print(json.dumps(dict(cubature_raw_nodes_per_link=36,two_native_link_nodes=1296,monomial_basis_through_degree5=126,exact_icosahedron_moments=cnt,actual_beta8_max_staple_t48_scalar_nodes=[[float(l),float(u)] for l,u in G],actual_t48_weights=[[float(l),float(u)] for l,u in W],global_signed_integral='UNKNOWN')))
