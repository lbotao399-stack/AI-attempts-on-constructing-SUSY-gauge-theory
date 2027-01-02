"""Exact finite normalization and quadratic symmetry checks, not an RG replay."""
import itertools
import sympy as s
I=s.I
g0=s.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]])
g1=s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]])
g5=s.diag(1,1,-1,-1)
Id=s.eye(4)
d=[(1,0),(0,1),(-1,0),(0,-1)]
H={(1,0):g5*(-Id+g0)/2,(0,1):g5*(-Id+g1)/2,
   (-1,0):g5*(-Id-g0)/2,(0,-1):g5*(-Id-g1)/2}
a=0;count=0
for p in itertools.permutations(d):
    x=y=area=0; m=Id
    for step in p:
        area+=x*step[1]
        x+=step[0];y+=step[1]
        m=(m*H[step]).applyfunc(s.expand)
    assert (x,y)==(0,0)
    if area:
        tr=s.simplify(s.trace(m))
        assert tr==-s.Rational(1,2)
        a+=tr*area**2;count+=1
assert count==8 and a==-4
assert -8*a/16**4==s.Rational(1,2048)
print("PASS eight literal plaquette loops, spin trace -1/2, shell coefficient 1/2048")
x=s.symbols("p0:4")
a,b,c=s.symbols("a b c")
K=s.Matrix(4,4,lambda i,j: a*x[i]**2+b*sum(x[k]**2 for k in range(4) if k!=i) if i==j else c*x[i]*x[j])
Ward=K*s.Matrix(x)
eqs=[coeff for p in Ward for coeff in s.Poly(p,*x).coeffs()]
sol=s.solve(eqs,(a,c),dict=True)
assert sol==[{a:0,c:-b}]
assert (K.subs(sol[0])-b*(sum(z*z for z in x)*Id-s.Matrix(x)*s.Matrix(x).T)).applyfunc(s.simplify).is_zero_matrix
print("PASS signed-coordinate quadratic Ward reduction")
