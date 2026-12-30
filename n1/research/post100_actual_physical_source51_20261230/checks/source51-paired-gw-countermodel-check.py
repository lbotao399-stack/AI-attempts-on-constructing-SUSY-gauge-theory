"""Finite algebraic diagnostic only, no Wilson gauge-law claim."""
from fractions import Fraction as F
import sympy as sp
from itertools import product
s,m,p,q=sp.symbols("s m p q",positive=True)
t=sp.sqrt(s*(1-s))
D=sp.Matrix([[s,t],[-t,s]])
G=sp.diag(1,-1)
I=sp.eye(2)
def simp(M): return M.applyfunc(sp.simplify)
assert simp(D+D.T-2*D.T*D)==sp.zeros(2)
assert simp(D.T-G*D*G)==sp.zeros(2)
assert simp(D.T*D-s*I)==sp.zeros(2)
K=simp((I-D)*D.inv())
assert simp(K+K.T)==sp.zeros(2)
assert simp(G*K+K*G)==sp.zeros(2)
assert simp(K.T*K-(1-s)/s*I)==sp.zeros(2)
assert sp.simplify((D+sp.diag(p,q)*(I-D)).det()-s-(1-s)*p*q)==0
assert sp.simplify((D+m*(I-D)).det()-s-(1-s)*m*m)==0
# All algebraic placement inequalities on exact finite toy ensembles.
cases=0
for n,K0 in product([2,3,4,8,16,32,64], [4,5,10]):
    V=n**4; a=F(1,n); rho=F(1,7); M=F(2,5)
    jc=2*(V-1); jo=2*(K0*V-1)+4; jbg=6
    assert M*((1-F(1,V))*jbg+F(jc,V))<=8*M
    assert M*((1-F(1,V))*F(jbg,2)+F(3*jc,2*V))<=M*((1-F(1,V))*F(jbg,2)+F(jo,2*V))
    # Charged/ordinary exact coefficient ratio; the large common background cancels before arithmetic.
    ratio=F(1,4*K0)  # p0 / p_* = (s0/s)*(1/2)^2
    w_over= M*ratio/(a*a*rho*rho); w=w_over/(1+w_over)
    assert 0<w<1 and a*a*rho*rho*w/((1-w)*ratio)==M
    for b in [F(1,4), F(1,8),F(1,16)]:
      c=F(1,V); o=F(1,K0*V); bg=F(1,2)
      def reg(s): return 2*(1-s)/s*(s/(s+b*b))**2
      c_reg=reg(c); o_reg=reg(o)+2*reg(bg)
      assert abs(M*F(1,V)*(c_reg-o_reg))<=M*F(3,V)/(2*b*b)
      # At charged center zero leverage co-localizes with the actual small nonzero mode.
      if c<b*b:
          assert M*jc>=M*V
      cases+=1
print(f"PASS symbolic GW/contact/profile identities; {cases} exact rational finite ensemble checks")
