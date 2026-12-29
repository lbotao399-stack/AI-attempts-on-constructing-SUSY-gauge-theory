import sympy as s
I=s.I;J=s.Matrix([[0,1],[-1,0]]);C=s.diag(-J,J);Ci=C.inv()
P=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)];Z=s.zeros(2);E=s.eye(2)
gamma=[Z.row_join(-I*p).col_join((I*p).row_join(Z)) for p in P]+[Z.row_join(E).col_join(E.row_join(Z))]
t=[g*Ci for g in gamma]
v=[tuple(t[mu][0,i] for mu in range(4)) for i in [2,3]]
assert v==[(-I,-1,0,0),(0,0,I,-1)]
chi=[(C*g)[0,:] for g in gamma]
assert all(r==-g[1,:] for r,g in zip(chi,gamma))
for i,vi in enumerate(v):
 r=sum((vi[mu]*chi[mu] for mu in range(4)),s.zeros(1,4))
 assert r==s.Matrix([[2*int(j==i+2) for j in range(4)]])
# Charges(3) c2=-4 from positive free flux. Canonical V=Araw/2.
sJ,rF,rX,g=s.symbols('s_J rho_F rho_X g',nonzero=True)
c2=-4
# qnative=sJ Q^0_-; Q^0_- Araw_mu=c2 gamma_mu X at row 1.
# chi_mu=-gamma(row1), so qnative V=(-sJ*c2/2) chi.
coefV=-sJ*c2/2
assert coefV==2*sJ
zeta_raw=-coefV*g
# Rotate p and chi together; x=p c=D chi/rhoX; Z scale rhoX^-2, X rhoX^-3.
D=I*P[0]; assert D.det()==1
zeta_native=s.simplify(rX*zeta_raw)
Qstar=-4*sJ*rX/rF
zeta_hat=s.simplify(zeta_native/Qstar)
assert zeta_hat==rF*g/2
assert zeta_hat.subs(rF,2)==g
alpha_hat=-g**2/(32*s.pi**2)
assert s.simplify(alpha_hat/zeta_hat.subs(rF,2))==-g/(32*s.pi**2)
print('native p directions = raw two-endpoint checker directions, χ_v=2Xraw dotted')
print('qnative V charge factor',coefV,'using c2=-4 and V=Araw/2')
print('ζ_χ/g=',s.simplify(zeta_raw/g),'ζ_BF,hat/g=',s.simplify(zeta_hat/g),'at rho_F=2 -> +1')
print('αhat/ζhat benchmark =',s.simplify(alpha_hat/zeta_hat.subs(rF,2)))
print('PASS — ordinary conditional normalization only, no actual ζ')
