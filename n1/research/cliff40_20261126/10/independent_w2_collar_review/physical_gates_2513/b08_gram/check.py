from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
p=Path(__file__).parent
pins={'Fock.md':'4c9edde331c89a889dc235e0963b2a290614afae04bac08ee0ce5c687c359a0b',
'marks.md':'7cf0fa0b45f3aae967a5ec416c14dd34f62b8b1df9b0b91dd011d8c63e2345cb',
'physical.md':'aa2a8bceea2a7e4cd742820abcd86bb15d84f74126b8be89b7c3e31b9524c53a',
'positive.md':'fbc737c16ad3400d4849adc680dea90e0c4f5531c03427d9efda097ccc8f0f08',
'thermal.md':'698530ada155de378f8d253223a01626a196038f6cdda30c37fde86f7c2e4e31'}
for a,h in pins.items():assert sha256((p/a).read_bytes()).hexdigest()==h
N=36;V=N**4;Vs=N**3;t=12;eta=F(1,12*V);p0=N-t-3;q0=t-3
assert (p0,q0)==(21,9)
Zlo_exp=17*V
# Bound exp with rational recurrence and geometric majorant in chosen positive range.
def exp_up(x,n=22):
 term=F(1);sm=term
 for k in range(1,n+1):
  term*=x/k;sm+=term
 r=x/(n+1)
 return sm+term*r/(1-r)
e=F(1)/(1-eta**2)
assert exp_up(e)<F(2719,1000)
assert e/2<F(500001,1000000)
# Actual model theorem source pins, auxiliary exact rational test for complete
# spin projection, ordered source slots and normalization; no interacting values.
ls=(F(1),F(4,5),F(3,10));S=range(len(ls));Z=sum(a**N for a in ls)
C=[[0,0,1,0],[0,0,0,1],[-1,0,0,0],[0,-1,0,0]]
A=lambda i,j,h: F((i+1)*(j-2)+(j+1)*(h-1),7)
B=lambda i,j,h: F((i-h)**2+3*j+1,11)
# X from full actual-mark-shaped sink, Y spin-rotated reflected full probe.
Y=lambda i,j,k:sum(C[l][k]*B(j,i,l) for l in range(4))
def pow0(i,j,p,q):return ls[i]**p*ls[j]**q
def hanti(i,j):return (pow0(i,j,p0,q0)+pow0(i,j,q0,p0))*(ls[j]**2-ls[i]**2)/(4*Z)
ward=sum(hanti(i,j)*sum(A(i,j,k)*Y(i,j,k) for k in range(4)) for i in S for j in S)/Vs
def norm(s,bal):
 return sum((pow0(i,j,p0,q0)+pow0(i,j,q0,p0))
          *sum((bal*A(i,j,k)+s/ bal*(ls[j]**2-ls[i]**2)*Y(i,j,k))**2 for k in range(4))
          for i in S for j in S)/(Z*Vs)
for bal in (F(1),F(2),F(3,5)):
 l,h=norm(1,bal),norm(-1,bal)
 assert l>=0 and h>=0 and (l-h)/16==ward
# Signed near exact enclosure extraction when raw intervals share the SAME Z.
def getbounds(np,nm,Z):
 zp,zm=Z
 if not (0<zp<=zm):raise ValueError('same physical signed Z unresolved')
 a,b=np[0]-nm[1],np[1]-nm[0]
 ss=[u/(16*v) for u in (a,b) for v in Z]
 return min(ss),max(ss)
z=F(2)
v=getbounds((F(2),F(21,10)),(F(3),F(31,10)),(z,z))
assert v[1]<0
try:getbounds((F(2),F(2)),(F(3),F(3)),(F(0),F(1)))
except ValueError:pass
else:raise AssertionError('uncertified raw normalization accepted')
tol=F(1,40_000_000)
assert (8*tol+8*tol)/16==tol
print(json.dumps(dict(scope='matched original beta8 vacuum positivity and exact k=0 Gram extraction; physical positive norm values not yet acquired',
  pins=pins,N=N,Vs=Vs,matched_signed_Z_proof_exponent=Zlo_exp,
  whole_cap_Z_ratio_upper='2719/1000',whole_cap_state_trace_norm_upper='500001/1000000',
  physical_word_lengths=[34,36,38],gram_source_sym_acquisition_forms=4,
  normalized_positive_gram_halfwidth_each=str(8*tol),
  auxiliary_exact_polarization=True,actual_beta8_gram_moments_present=False),indent=2))
