from hashlib import sha256
from pathlib import Path
from fractions import Fraction as F
from json import dumps
from math import comb
p0=Path('/tmp/ward-N36-bypass-fourth.o9HPgK/check.py')
assert sha256(p0.read_bytes()).hexdigest()=='b51ce9e019226d5c60e5378442e901837ad42658deeddd305ad8ef475b3b5fd5'
exec(compile(p0.read_text().split("t=s.symbols('t')")[0],str(p0),'exec'))
p=s.symbols('p'); u=y*y/4;t0=p*u
id=s.eye(16)
assert (T*(T+u*z*id)*(T+u/z*id)).applyfunc(s.factor)==s.zeros(16)
assert s.factor((id-p*T).det(method='domain-ge')-(1+t0*z)**4*(1+t0/z)**4)==0
# Initial sequence for formal resolvent; retained prior prefix binds n=1,2.
eq(s.trace(G[4:8,:4]),2*y/z);eq(s.trace(g0*G[4:8,:4]),2*y/z)
for n in (0,1,2):
 W=(T**n*G)[4:8,:4]
 # Coefficients of exact closed forms expanded in p match initial recurrence data.
 F1=2*y/z*(-u/z)**n
 F2=F1+(x*x*y*(-u*z)**(n-1) if n else 0)
 eq(s.trace(W),F1);eq(s.trace(g0*W),F2)
t,w,q=s.symbols('t w q');c=2*q*q-1; W=1+2*c
def H(poly):
 return sum(F(int(b))*F(comb(2*k,k),(k+1)*4**k)for (j,),b in s.Poly(poly,q).terms()if j%2==0 for k in [j//2])
assert [H(W),H(W**2)]==[0,1]
D=1+w*t+w*t*t+t**3
def avg(f):
 poly=s.Poly(s.expand(f),w)
 return s.expand(poly.coeff_monomial(1)+poly.coeff_monomial(w**2))
f1=avg(D*(w*(1+2*t)+3*t**2))
f2=avg(D*(3+(2*t+t**2)*w))
assert f1==t+6*t*t+2*t**3+3*t**5
assert f2==3+2*t*t+6*t**3+t**4
C1=2*y*f1.subs(t,t0)/3;C2=C1+p*x*x*y*f2.subs(t,t0)/3
assert s.Poly(C1,p).degree()==s.Poly(C2,p).degree()==5
for j in [C1,C2]:assert s.expand(j).coeff(p,2)==y**5/4
amin=F(4)-F(1,2592)
assert amin**-24/4<F(1,2**49)
assert 3*F(1,2**49)**2<F(1,2**96)
e=F(1,200);e=2*e/(1+e*e);Fs=-2*e+4*e**3
out=[]
for m in [F(-1,2592),F(1,2592)]:
 a=4+m;y=a**-12;x=1/a;t=y*y/4
 C1=Fs**2*2*y*(t+6*t*t+2*t**3+3*t**5)/3
 C2=C1+Fs**2*x*x*y*(1+F(2,3)*t*t+2*t**3+t**4/3)
 pol2=Fs**2*y**3/6;pol4=Fs**2*y**5/4
 for C,e in [(C1,pol2),(C2,pol2+Fs**2*x*x*y)]:
  assert 0<C-e-pol4<e*F(1,2**96)
 out.append(dict(m=str(m),d1=float(-C1/2),d2=float(-C2/2)))
print(dumps(dict(selected_tag_pair_degree=5,all_orders_haar=True,whole_exterior=False,
 beyond_order_four_relative_cap='2^-96',actual_endpoint_centered_displays=out),sort_keys=True))
