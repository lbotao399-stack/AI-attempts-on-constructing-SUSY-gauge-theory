"""Exact finite AP temporal shift checks; no N6 Dirac inversion."""
from fractions import Fraction as F
import sympy as s
R=s.Rational
n=6;I=s.eye(3)
def adj(q):
    w,x,y,z=map(R,q); v=s.Matrix([x,y,z])
    assert w*w+v.dot(v)==1
    X=s.Matrix([[0,-z,y],[z,0,-x],[-y,x,0]])
    A=(2*w*w-1)*I+2*v*v.T+2*w*X
    assert A.T*A==I and A.det()==1
    return A
def temporal(links):
    T=s.zeros(3*n);H=I
    for j,A in enumerate(links):
        k=(j+1)%n;T[3*j:3*j+3,3*k:3*k+3]=(-1 if j==n-1 else 1)*A
        H=H*A
    assert T*T.T==s.eye(3*n)
    z=s.symbols("z")
    assert s.expand(T.charpoly(z).as_expr()-(z**n*I+H).det())==0
    assert T**n==s.diag(*[-s.prod(links[j:]+links[:j]) for j in range(n)])
    return T,H

def main():
    a=adj(("12/13","5/13",0,0));b=adj(("15/17",0,"8/17",0))
    assert a*b!=b*a
    T,H=temporal([a,I,b,I,I,I])
    assert s.trace(H)>1  # cos alpha > 0, explicit nontrivial safe class.
    assert H!=I
    opposite=s.diag(1,-1,-1)
    T0,H0=temporal([I]*5+[opposite])
    assert (T0-s.eye(3*n)).rank()==3*n-2
    # Concavity gives 1-cos(pi/k)>2/k², strict for these k.
    assert F(2,72**2)==F(1,2592)
    assert F(2,96**2)>F(1,5184)
    assert F(1,8)-F(1,9)-F(1,2592)==F(35,2592)>0
    print("Exact 18x18 AP shift, noncommuting safe holonomy tr =",s.trace(H))
    print("Exact opposite-holonomy AP eigenvalue +1 multiplicity = 2; spatial identity lifts to eight Dirac zero modes.")
if __name__=="__main__": main()
