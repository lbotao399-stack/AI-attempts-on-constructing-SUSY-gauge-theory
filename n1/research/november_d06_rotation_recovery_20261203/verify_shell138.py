"""Exact finite checks of the D06 shell finite-symbol and one-form filtering algebra."""
from fractions import Fraction as Q
from hashlib import sha1
from pathlib import Path
from math import factorial
from itertools import product
H=Path(__file__).resolve().parent
S='n1/research/november_d06_rotation_recovery_20261203'
P={'double_shell137.md':'4af341540d180e6e45af8b0722290289cd2d4de2','capped_source_trace135.md':'754a39db6bee776b6476764634c341c3329efa33','near_angular_window.md':'42dd68ec970da91dcce4d638c9515416465b43cd','collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96','clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4','actual_noise_localization.md':'5bfded6d3b6d93a0eddba199b4398323e53ac015'}
for n,h in P.items():
 raw=next(p for p in (H/n,H.parent/'r137_leads/replay_repo'/S/n) if p.is_file()).read_bytes()
 assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==h
# Actual Markov algebra in a nonsymmetric positive prior and garbling, not Wilson evidence.
tower=0
for seed in range(1,8):
 U=range(3); J=range(4); Y=range(3)
 def dist(vals):return [Q(i,sum(vals)) for i in vals]
 p=dist([seed+1,3,6]); k=[dist([1+(i*j+seed*j+i)%7 for j in J]) for i in U]
 k2=[dist([2+(seed*y+j*y+j)%5 for y in Y]) for j in J]
 w=lambda i,j,y:p[i]*k[i][j]*k2[j][y]
 f=[Q((i+1)**2+seed*i,seed+1) for i in U]
 u=[sum(w(i,j,y)*f[i] for i in U for y in Y)/sum(w(i,j,y) for i in U for y in Y) for j in J]
 v=[sum(w(i,j,y)*f[i] for i in U for j in J)/sum(w(i,j,y) for i in U for j in J) for y in Y]
 g=[u[j]-sum(k2[j][y]*v[y] for y in Y) for j in J]
 d=[sum(k[i][j]*g[j] for j in J) for i in U]
 dual=sum(p[i]*f[i]*d[i] for i in U); cost=sum(p[i]*d[i]**2 for i in U)
 ej=sum(w(i,j,y)*g[j]**2 for i in U for j in J for y in Y)
 assert dual==sum(w(i,j,y)*(u[j]-v[y])**2 for i in U for j in J for y in Y)
 assert cost<=ej<=dual
 assert ej-cost==sum(w(i,j,y)*(g[j]-d[i])**2 for i in U for j in J for y in Y)
 tower+=3
# Finite homogeneous tensor Gram, rotated unit tangent derivative norms.
tn=0
pts=[(Q(3,5),Q(4,5)),(Q(-5,13),Q(12,13)),(Q(7,25),Q(-24,25))]
def word(u,w):
 p=Q(1)
 for i in w:p*=u[i]
 return p
for x,y in product(pts,repeat=2):
 v=(-x[1],x[0])
 for n in range(8):
  words=list(product(range(2),repeat=n))
  dx=[sum(v[w[i]]*word(x,w[:i]+w[i+1:]) for i in range(n)) for w in words]
  assert sum(word(x,w)*word(y,w) for w in words)==sum(a*b for a,b in zip(x,y))**n
  assert sum(dv*word(x,w) for dv,w in zip(dx,words))==0
  assert sum(dv**2 for dv in dx)==n
  tn+=3
# The spin power D is a cutoff, not equality of exponents. Positive state overlap,
# projected-product error and shifted derivative Poisson recursion tested exactly.
cap=0
for c in (Q(1),Q(2,3),Q(8,9),Q(99,100)):
 for s in range(1,80):
  assert 0<=1-c**s<=s*(1-c)
  cap+=1
for b in (Q(2,3),Q(3),Q(7,3)):
 for d in range(12):
  assert sum(n*b**n/factorial(n) for n in range(d+1,20))==b*sum(b**n/factorial(n) for n in range(d,19))
  cap+=1
# True algebra of H1's weighted symmetric part for unequal-size layers,
# indefinite off-diagonal Hessian and arbitrary same-layer terms.
layer=0
for seed in range(1,8):
 levels=[0,0,1,1,1,2,3,3,4]
 n=len(levels)
 K=[[Q((i+j+seed*i*j)%9-4,3) if abs(levels[i]-levels[j])<=1 else Q(0) for j in range(n)] for i in range(n)]
 for z in (Q(3,2),Q(7,6),Q(5,4)):
  for i,j in product(range(n),repeat=2):
   v=z**(levels[i]-levels[j]); ans=K[i][j]*((v+1/v)/2-1)
   assert ans==(K[i][j]*((z+1/z)/2-1) if abs(levels[i]-levels[j])==1 else 0)
   layer+=1
# Full price needed in the exponent; d/r can be as small as a few log N.
rate=0
for L in (10,40,80,330):
 for beta in (Q(9),Q(36,5)):
  for B in (8,11,65):
   for m in (B*L,2*B*L,8*B*L):
    C=Q(7); eta=Q(B*L,m); t=Q(m*m,1)/(2*C*beta*B*L); cutoff=13*L/t
    assert 0<eta<=1 and -eta*m+C*beta*eta**2*t==-Q(B*L,2) and t*cutoff==13*L
    rate+=1
print(f'{len(P)} source pins; {tower} nested regression, {tn} tensor Gram/tangent, {cap} cap/tail, {layer} weighted symmetric blocks, {rate} annulus rate checks PASS')
