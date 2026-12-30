"""Free separated RR derivative for #946 mixed Ward reader, native field order."""
import sympy as s
I=s.I; sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
E=s.eye(2);Z=s.zeros(2)
def b(A,B,C,D):return A.row_join(B).col_join(C.row_join(D))
G=[b(Z,-I*p,I*p,Z) for p in sig]+[b(Z,E,E,Z)]
eps=s.Matrix([[0,1],[-1,0]]);C=b(-eps,Z,Z,eps);Ci=C.inv()
t=[(g*Ci)[:2,2:] for g in G];ed=Ci[2:,2:].inv()
x=s.symbols('x1:5',real=True);r2=sum(z*z for z in x)
S=-sum((G[i]*x[i] for i in range(4)),s.zeros(4))*Ci/r2**2
V=[[sum(ed[a,b]*t[mu][0,b] for b in range(2)) for mu in range(4)] for a in range(2)]
# R_{a dot b}=sum X_a X_dot b. In field order <(X_a X_dot b)(x)(X_c X_dot d)(0)>
# nonzero cross pairing +<X_a X_dot d><X_dot b X_c>; no same-chirality pair.
corr=[3*S[0,3]*S[2+a,1] for a in range(2)]
Dr=sum(V[a][mu]*s.diff(corr[a],x[mu]) for a in range(2) for mu in range(4))
print('D= <U++(x) R_{-dot-}(0)> times pi^4:',s.factor(Dr))
print('at +e4',s.simplify(Dr.subs(dict(zip(x,[0,0,0,1])))))
print('at -e4',s.simplify(Dr.subs(dict(zip(x,[0,0,0,-1])))))
# u=1/2 from normalized tree qX, v=u κ/4=κ/8, KJ=-3v D.
print('KJ coefficient per kappa at +e4:',s.simplify(-s.Rational(3,8)*Dr.subs(dict(zip(x,[0,0,0,1])))))
