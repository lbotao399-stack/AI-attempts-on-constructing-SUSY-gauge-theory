"""Independent symbolic Clifford reduction of bare W4 axial contraction at p=0."""
import sympy as s
I=s.I
G=[s.Matrix(z) for z in [
[[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]],
[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],
[[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]],
[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]]]
Id=s.eye(4); Gamma=G[0]*G[1]*G[2]*G[3];assert Gamma==s.diag(1,1,-1,-1)
P0m=(Id+Gamma)/2;P0p=(Id-Gamma)/2
Bp=-P0m*G[0]*P0p/2;Bdag=Bp.conjugate().T
norm=s.trace(Bdag*Bp);assert norm==s.Rational(1,2)
x=s.symbols('x1:5', real=True);u=s.symbols('u1:5',real=True);v=s.symbols('v1:5',real=True)
b=-1+2*sum(x);ss=[2*u[i]*v[i] for i in range(4)];cc=[1-2*a for a in x]
H=Gamma*(b*Id+I*sum((ss[i]*G[i] for i in range(4)),s.zeros(4)))
dH=Gamma*(ss[0]*Id+I*cc[0]*G[0])
S=[s.Integer(0)]*3
for n in range(4):
 V=Gamma*(v[n]*G[n]-I*u[n]*Id)
 B=Bdag*P0m*V; C=V*P0p
 S[0]+=s.trace(B*dH*C)
 S[1]+=s.trace(B*(H*dH-dH*H)*C)
 S[2]+=s.trace(B*H*dH*H*C)
def reduction(z):
 z=s.expand(z)
 for i in range(4):
  z=s.rem(z,v[i]**2-(1-x[i]),v[i]);z=s.rem(z,u[i]**2-x[i],u[i])
 return s.factor(s.expand(z))
T=[reduction((-I/(8*norm))*z) for z in S]
print('T0,T1,T2',T)
assert not any(vv in a.free_symbols for a in T for vv in [*u,*v])
c=1-2*x[0];s2=4*x[0]*(1-x[0]);uu=2*sum(x[1:]);P=sum(x[i]*x[j] for i in range(1,4) for j in range(i+1,4));omega2=1+4*x[0]*uu+8*P
# L=T0/ω+T1/ω²−T2/ω³. Multiply ω³ then compare as polynomial in ω with ω² fixed.
om=s.symbols('omega')
lhs=T[0]*om**2+T[1]*om-T[2]
rhs=s.Rational(1,2)*((uu-2-8*c*P)*om+(1-3*c)*om**2-s2*uu*(uu-3))
assert s.simplify(s.rem(s.expand(lhs-rhs),om**2-omega2,om))==0
print('PASS exact symbolic Clifford reduction to L/ω factors')

