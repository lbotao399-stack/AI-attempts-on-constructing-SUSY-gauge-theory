"""Exact finite checks only: two-site 12-component/site Gaussian and outer-law caution."""
from fractions import Fraction as F
import sympy as s
x, y, m = s.symbols('x y m')
C = s.diag(*[s.Matrix([[0,1],[-1,0]]) for _ in range(6)])
assert C.T == -C and C*C.T == s.eye(12)
assert sum(1 for i in range(12) for j in range(i+1,12) if C[i,j]) == 6
# Order spin/color pairs adjacent then site inside the pair. In each pair
# order (site1a,site1b,site2a,site2b). Its Pf = (A+x)(B+y)-L^2.
def direct(a,b,l):
    k=s.kronecker_product(s.Matrix([[a+x,l],[l,b+y]]), C[:2,:2])
    z=k[0,1]*k[2,3]-k[0,2]*k[1,3]+k[0,3]*k[1,2]
    assert s.expand(z-((a+x)*(b+y)-l*l))==0
    return z**6
def jets(z,at):
    c=z.subs(at)
    fx=s.diff(z,x).subs(at)/c
    fy=s.diff(z,y).subs(at)/c
    hh=s.diff(z,x,y).subs(at)/c-fx*fy
    return c,fx,fy,hh
z1,z2=direct(3,4,1),direct(5,6,2)
n=0
for den in (23,37,61):
  for num in range(-5,6):
    u=s.Rational(num,den); at={x:u,y:u}
    V=[jets(z,at) for z in (z1,z2)]
    H=jets((z1+2*z2)/3,at)[-1]; denm=V[0][0]+2*V[1][0]
    p=[V[0][0]/denm,2*V[1][0]/denm]
    within=sum(t*v[3] for t,v in zip(p,V))
    outer=p[0]*p[1]*(V[0][1]-V[1][1])*(V[0][2]-V[1][2])
    assert H==within+outer and outer!=0
    for (a,b,l),v in zip(((3,4,1),(5,6,2)),V):
        S=(a+u)*(b+u)-l*l
        assert v[3]==-6*l*l/S**2
        # Shift of the whole sea is the sum of both site derivatives.
        f=-6*l*l/((a+x)*(b+y)-l*l)**2
        assert (s.diff(f,x)+s.diff(f,y)).subs(at)==s.diff(f.subs({x:m,y:m}),m).subs(m,u)
    n+=1
for eps in (F(1,3),F(1,29)):
    for A in (6,12,1200):
        rho=eps/(108*A)
        assert 2*rho*A+eps/54==eps/27
        assert rho/2+rho/4+rho/4+rho/4<2*rho
# diagonal W commutator is (w_i-w_j)K_ij, vanishes only for uniform W generally.
K=s.Matrix([[0,1],[-1,0]])
W=s.diag(x,y)
assert W*K-K*W==s.Matrix([[0,x-y],[x-y,0]])
print(f'PASS: six onsite monomials, two literal Pf fibers; {n} rational sea shifts, connected outer corrections, third directions; local contact and radius budget.')
