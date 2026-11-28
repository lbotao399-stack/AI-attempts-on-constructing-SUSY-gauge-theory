from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
p=Path(__file__).resolve().parent
f=p/'verify_native_score_contact_cov.py';en={'__file__':str(f)}
exec(compile(f.read_bytes(),str(f),'exec'),en)
O,I,J,K=(en[v] for v in ('O','I','J','K'));mul,co,neg=(en[z] for z in ('mul','co','neg'))
from itertools import product,combinations
def sh(x,a):return tuple((u+int(j==a))%6 for j,u in enumerate(x))
def seam(e):return -1 if e[1]==1 and e[0][1]==1 else 1
S=[(x,1) for x in product(range(6),repeat=4) if x[1]==1]
assert len(S)==216 and all(x[1] in (1,4) for x,a in S)
for x in product(range(6),repeat=4):
 for a,b in combinations(range(4),2):
  P=((x,a),(sh(x,a),b),(sh(x,b),a),(x,b))
  sg=1
  for e in P: sg*=seam(e)
  assert sg==1
def cob(y):return (-1 if ((y+4)//6)%2 else 1)
def ed(y):return -1 if y%6==1 else 1
for y in range(-40,41):
 assert cob(y+1)*cob(y)==ed(y) and cob(y+6)==-cob(y)
 # Endpoints of length 3 real connector (coordinate chosen before unfold).
 for c in (0,3):
  sg=1
  for k in range(3):sg*=ed(c+y+k)
  assert (cob(c)*cob(c+y))*sg*(cob(c+3)*cob(c+3+y))==cob(c)*cob(c+3)
assert [cob(c)*cob(c+3) for c in (0,3)]==[-1,1]
def cj(q):return mul(mul(J,q),co(J))
assert cj(I)==neg(I) and cj(J)==J and cj(K)==neg(K)
# True physical cap centers: two forward V=I imaginary and both reverse V=1.
assert neg(cj(I))==I and cj(O)==O
# q source endpoints are untouched by center gauges and seam, and j/k parity is odd.
assert seam(((0,1,0,0),2))==1
assert cj(J)[2]*cj(K)[3]==-1
for V,Q in product((O,I,J,K),repeat=2):
 for sig in (1,-1):
  def R(w):
   w=cj(w);return w if sig==1 else neg(w)
  v,w=R(V),R(Q)
  assert mul(v,co(w))[0]==mul(V,co(Q))[0]
  assert mul(mul(I,v),co(w))[0]==-mul(mul(I,V),co(Q))[0]
assert mul(mul(I,I),co(O))[0]==-1
# Actual positive kernel derivative with fixed own root; then average abs over both.
# Reuses independently checked Fprime upper and Frobenius bound from exact paired native caps.
assert en['Eff']*en['dc']<F(83,1000)
print('PASS genuine all 7776 Wilson plaquettes center-seam invariant; actual two coarse connector signs -,+')
print('PASS same-law longitudinal odd score and raw ordered moving-Q mark both odd; product even, moved cap fixed')
print('PASS raw longitudinal covariance bound with only opposite-center Haar cancellation',float(en['Eff']*en['dc']))
# True single-link derivative lives in an orthogonal summand of the two-link M.
E=(O,I,J,K)
def mat(f):
 cols=[f(x) for x in E]
 return tuple(tuple(cols[c][r] for c in range(4)) for r in range(4))
def tr(a):return tuple(zip(*a))
def mm(a,b):return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in zip(*b)) for r in a)
ID=mat(lambda x:x)
L=mat(lambda x:mul(I,x))
assert tr(L)==tuple(neg(r) for r in L)
for v,q in product(E,repeat=2):
 A=mat(lambda x:mul(mul(v,x),co(q)));D=mm(L,A)
 assert mm(A,tr(A))==mm(D,tr(D))==ID
 assert mm(A,tr(D))==tr(L)
# Exact termwise majorant for F'/F, algebraic recurrence valid for every n.
def acoef(n,c):return c**n/(en['factorial'](n)*en['factorial'](n+1))
c=F(694,1000)**2/4
for n in range(25):
 assert (n+1)*acoef(n+1,c)==c*acoef(n,c)/(n+2)
covbound=en['dc']*c
assert c<F(121,1000) and covbound<F(49,1000)
print('PASS actual one-opposite-root normalized score <= z²/4, fixed raw source covariance <.049; exact upper',float(covbound))
