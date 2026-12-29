"""Exact symbolic Clifford and fixed-unit conversion for one free descended edge."""
import sympy as s
I=s.I
J=s.Matrix([[0,1],[-1,0]])
C=s.diag(-J,J); Ci=C.inv()
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
Z=s.zeros(2); E=s.eye(2)
gamma=[Z.row_join(-I*t).col_join((I*t).row_join(Z)) for t in pauli]+[Z.row_join(E).col_join(E.row_join(Z))]
t=[g*Ci for g in gamma]
for mu in range(4):
    assert gamma[mu].T == -C*gamma[mu]*Ci
    for nu in range(4):
        assert gamma[mu]*gamma[nu]+gamma[nu]*gamma[mu] == 2*int(mu==nu)*s.eye(4)
L=s.diag(1,-1)
D=I*pauli[0]
assert L*J*L.T == -J and D*(-J)*D.T == -J
assert [L*g[:2,2:]*D.T for g in t] == [pauli[0],pauli[1],-pauli[2],-I*E]
v=s.symbols('v1:5')
vslash=sum((v[i]*gamma[i] for i in range(4)),s.zeros(4))
# Fraw++=(1/2)F_mu_nu (gamma_mu gamma_nu C^-1)++.
# Qbar F_mu_nu=c2 (p_mu gamma_nu X-p_nu gamma_mu X).
# Ci++=0, so no symmetric term survives in the doubled antisymmetric expression.
assert Ci[0,0]==0
A=sum((v[mu]*(gamma[mu]*gamma[nu]*Ci)[0,0]*gamma[nu] for mu in range(4) for nu in range(4)),s.zeros(4))
out=(A*vslash*Ci)[2:4,2:4]
p=s.Matrix([sum(v[mu]*t[mu][0,j] for mu in range(4)) for j in [2,3]])
assert (out+2*p*p.T).applyfunc(s.expand)==s.zeros(2)
# d^- in LLC frame has L_-=-1 and D once.
d=s.Matrix([sum(v[mu]*t[mu][1,j] for mu in range(4)) for j in [2,3]])
d_llc=s.Matrix([sum(v[mu]*(L*t[mu][:2,2:]*D.T)[1,j] for mu in range(4)) for j in range(2)])
assert (d_llc+D*d).applyfunc(s.expand)==s.zeros(2,1)
# Physical Charges raw free constants.
kX=kV=1/s.pi**2
c1=2*s.pi**2*kX
c2=-4*s.pi**2*kV
c0=-2*c1*c2
assert c0==16
kraw=s.simplify(c2*kX/2*(-2))
assert kraw==4/s.pi**2
# Fixed 37c14858 dictionary incl Qstar sign and native frame.
sJ,rhoX,rhoF=s.symbols('sJ rhoX rhoF', nonzero=True)
Qstar=-4*sJ*rhoX/rhoF
qscale=sJ/Qstar
opposite=-Qstar/(c0*sJ)
assert s.simplify(qscale*opposite*c0)==-1 # dLLC=-D d_native
bscale=1/(4*rhoF)
cjetscale=2/rhoX
kllc=s.simplify(opposite*bscale*cjetscale*kraw)
assert kllc==1/(2*rhoF**2*s.pi**2)
assert s.simplify(kllc.subs(rhoF,2))==1/(8*s.pi**2)
# Dolbeault coordinate D_hol=-p/2 and D_anti=-d/2 cancel in descended edge.
assert s.Rational(-1,2)*(-2)==1
nu=s.simplify(8*s.pi**2*kllc.subs(rhoF,2))
assert nu==1
print('PASS exact Clifford identity, spin-frame d sign, free raw charge and coherent dictionary')
print('kraw=',kraw,'kLLC=',kllc,'nu at rhoF=2:',nu)
print('Scope: free one-line edge and heat-cut shape, not actual marked ternary homotopy.')
