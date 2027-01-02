import sympy as s
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
 import verify_heat_centered_marks as base
B=base.B; Bp=base.Bp; K=B.inv()*Bp
I=lambda P:P.get(15,0)
A=Bp*B.inv()
for m in range(16):
 P={m:1}
 F=base.subst(P,B)
 assert I(base.deriv(F,K))==s.trace(K)*I(F)
 # Compare chain rule in the two matrix coordinate conventions.
 assert base.deriv(F,K)==base.subst(base.deriv(P,A),B)
 for i in range(4):
  L=base.subst({1<<i:1},B)
  lhs=I(base.mul(L,base.deriv(F,K)))-s.trace(K)*I(base.mul(L,F))
  rhs=-I(base.mul(base.deriv(L,K),F))
  assert lhs==rhs
print('16 exact exterior masks, 64 odd-turn contact trace identities and chain rule PASS')
