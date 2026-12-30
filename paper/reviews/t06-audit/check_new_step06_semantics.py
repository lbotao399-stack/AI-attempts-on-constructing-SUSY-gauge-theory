from sympy import Rational, Symbol, simplify
# External test: coefficient of ordered generators for a two-component skew block.
def mul(a,b):
 c={}
 for p,x in a.items():
  for q,y in b.items():
   if p&q: continue
   sign=(-1)**sum((q&((1<<i)-1)).bit_count() for i in range(6) if p>>i&1)
   c[p|q]=simplify(c.get(p|q,0)+sign*x*y)
 return {k:v for k,v in c.items() if v!=0}
def add(*items):
 c={}
 for a in items:
  for k,v in a.items():c[k]=simplify(c.get(k,0)+v)
 return {k:v for k,v in c.items() if v!=0}
d=Symbol('d',nonzero=True); one={0:1}; sig1={1:1};sig2={2:1};l1={4:1};l2={8:1}
base=add(one,{12:d})
# Paper.Block kernel = λ^T C D λ/2 - (σ-λ)^T C(σ-λ)/2.
neg_noise=add(one,{3:-1,9:1,6:-1,12:-1})
# exp(- (σ1-λ1)(σ2-λ2)) has only degree 0 & degree 2.
# Cross sign: (σ1-λ1)(σ2-λ2) = σ1σ2 - σ1λ2 + σ2λ1 + λ1λ2.
full=mul(base,neg_noise)
assert full[15]==-d
assert mul(full,{3:1})[15]==d-1
assert simplify(mul(full,{3:1})[15]/full[15]-(1/d-1))==0
# UV20 exact positive kernel for same-dimensional Q=I, t=1/sqrt(3).
from sympy import sqrt
t=1/sqrt(3); kp=add({0:Rational(1,3)},{3:1,9:-t,6:t,12:t*t})
# For λ held zero, the deterministic substitution of σ product gives zero;
# full normalized physical kernel instead gives nonzero pair contact +1/3.
assert kp[0]==Rational(1,3) and kp[3]==1
assert simplify(mul(kp,base)[15]-d)==0
assert simplify(mul(mul(kp,base),{3:1})[15]/d-(Rational(1,3)+Rational(1,3)/d))==0
print('PASS: target pair=1/d; new doubled-field pair=1/d-1; UV20 positive kernel pair=(1+1/d)/3. Deterministic pullback omits new covariance.')
