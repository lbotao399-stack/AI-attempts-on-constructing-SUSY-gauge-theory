from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from flint import arb,ctx
import ast,json
ctx.prec=256;ctx.threads=1
A=lambda x:arb(x.numerator)/x.denominator if isinstance(x,F) else arb(x)
def d(t):s,m,e,_=t;return (-1)**s*F(m)*F(2)**e
def I(t):
 a,b=map(d,t);return arb(A((a+b)/2),A((b-a)/2))
p=Path('e07_kl_paired_quiet_wilson_moments.json');w=json.loads(p.read_text());V={ast.literal_eval(k):I(v)for k,v in w['W'].items()};B=list(V)
assert len(B)==19
S=[(F(0),F(1)),(F(3,5),F(4,5)),(F(4,5),F(3,5)),(F(12,13),F(5,13)),(F(24,25),F(7,25)),(F(60,61),F(11,61))]
T=[(F(-1),F(0)),(F(-3,5),F(4,5)),(F(0),F(1)),(F(3,5),F(4,5)),(F(1),F(0))]
def line(a,b):
 v=sum(x*y for x,y in zip(a[1:],b[1:]))
 return [a[0]**i*b[0]**j*v**k for i,j,k in B]
# Strongly pivot in rational max residual to avoid normal-equation rank tests.
C=[]
for (a,av),(b,bv),(u,v) in product(S,S,T):
 U=(a,av,F(0),F(0));Vv=(b,bv*u,bv*v,F(0))
 assert sum(x*x for x in U)==sum(x*x for x in Vv)==1
 C.append([line(U,Vv),U,Vv])
work=[[list(z[0]),i] for i,z in enumerate(C)]
Ls=[]
for j in range(19):
 i=max(range(len(work)),key=lambda r:abs(work[r][0][j]))
 u,k=work.pop(i)
 assert u[j]
 u=[x/u[j]for x in u];Ls.append(k)
 for w0,_ in work:
  y=w0[j]
  for h in range(j,19):w0[h]-=y*u[h]
# Exact inverse by solving transposed true row matrix.
Q=[[C[k][0][j]for k in Ls]+[F(i==j)for i in range(19)]for j in range(19)]
for j in range(19):
 k=next(k for k in range(j,19)if Q[k][j])
 Q[k],Q[j]=Q[j],Q[k];v=Q[j][j];Q[j]=[x/v for x in Q[j]]
 for k in range(19):
  if k==j:continue
  v=Q[k][j];Q[k]=[x-v*y for x,y in zip(Q[k],Q[j])]
assert all(row[:19]==[F(i==j)for j in range(19)]for i,row in enumerate(Q))
W=[sum(A(c)*V[b]for c,b in zip(r[19:],B))for r in Q]
for j,b in enumerate(B):
 assert sum(a*A(C[k][0][j])for a,k in zip(W,Ls)).overlaps(V[b])
M=V[0,0,0]
gain=sum(map(abs,W))/M
print('strict 19-row physical rational roster rank and |signed linear weights|/true Wilson mass',gain)
def e(a):m,p=map(int,a.man_exp());return (int(m<0),abs(m),p,abs(m).bit_length())
def enc(z):return [e(z.lower()),e(z.upper())]
nline=sum(all(x==0 for x in C[k][2][2:]) for k in Ls)
assert nline==13
# Collinear Q,V retain SO(2) around color1. w angular polynomial after
# all p,r,x integrations is univariate degree<=4 (not assumed even),
# so 3 Legendre directions; remaining rows use literal degree-5 icosa 12.
N=(nline*3+(len(Ls)-nline)*12)*3*12*34**2
out=dict(scope='full rank 19 original physical Q,V quaternions outside Q cut and uncut V, exact signed projection. Missing actual angular/radial D4 raw on these sites.',weight_unit_gain=enc(gain),atoms_per_mass_plan=N,collinear=nline,basis=B,rows=[dict(U=list(map(str,C[k][1])),V=list(map(str,C[k][2])),weight=enc(v))for k,v in zip(Ls,W)],pins={p.name:sha256(p.read_bytes()).hexdigest(),Path(__file__).name:sha256(Path(__file__).read_bytes()).hexdigest()})
Path('e07_kl_paired_quiet_invariant_roster.json').write_text(json.dumps(out,indent=2)+'\n')
