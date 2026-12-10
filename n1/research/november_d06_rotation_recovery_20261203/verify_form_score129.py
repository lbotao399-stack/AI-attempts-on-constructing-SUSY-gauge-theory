"""Exact weighted-form trace and coordinatewise clipped dual checks, all finite."""
from fractions import Fraction as F
from itertools import combinations, product
import sympy as s

def psd(a):
    for k in range(1,a.rows+1):
        for inds in combinations(range(a.rows),k):
            assert a.extract(inds,inds).det()>=0
def hs2(a):return s.trace(a.T*a)
U=s.Matrix([[s.Rational(3,5),-s.Rational(4,5),0],[s.Rational(4,5),s.Rational(3,5),0],[0,0,1]])
I=s.eye(3);assert U.T*U==I
fixtures=0
for scale in (2,3,4,5,8):
    for e in (s.Rational(1,3),s.Rational(1,5),s.Rational(1,8)):
        Ar=U*s.diag(s.Rational(1,scale),s.Rational(5,4),s.Rational(3,2))*U.T;A=Ar**2
        H=s.diag(0,s.Rational(-1,3),s.Rational(2,3))
        vals=[H[i,i] for i in range(3)]
        w=s.diag(*[1/(abs(x)+e) for x in vals])
        B=Ar*w*Ar
        Q=[s.diag(*(int(k==j) for k in range(3))) for j in range(3)]
        assert B==sum((Ar*p*w*p*Ar for p in Q),s.zeros(3))
        cap=sum(w[j,j]*hs2(Ar*Q[j]) for j in range(3))
        psd(cap*I-B) # each positive band weighted by its finite rank norm envelope.
        for z in range(1,6):
            J=s.Matrix([[z,1,-z],[1,s.Rational(z,2),1],[-z,1,1-z]])
            S=Ar.inv()*J*Ar.inv()
            val=s.trace(w*J*w*J)
            assert val==s.trace(B*S*B*S)>=0
            assert val<=hs2(B*S)
            psd(cap**2*I-B.T*B)
            assert hs2(B*S)<=cap**2*hs2(S)
            assert hs2(S)<=s.trace(A.inv()**2*J**2)
            fixtures+=1
clipped=0;sat=0
for B,c,a in product([F(1,3),F(1),F(5),F(9)],[F(1,20),F(1,7),F(1,2),F(2)],[F(k,9) for k in range(-50,51)]):
    h=(1 if a>=0 else -1)*min(abs(a)/(2*B),c)
    value=h*a-B*h*h
    assert value>=min(a*a/(4*B),c*abs(a)/2)
    if abs(a)<=2*B*c: assert value==a*a/(4*B)
    else:sat+=1;assert value>=c*abs(a)/2
    # For a bounded by L, the same dual cost controls a^2 with enlarged coefficient.
    L=max(F(1),abs(a));den=max(4*B,2*L/c)
    assert value>=a*a/den
    clipped+=1
print(f"PASS {fixtures} noncommuting weighted form-band and trace fixtures, {clipped} exact clipped dual costs ({sat} saturated), no surrogate continuum claim.")
