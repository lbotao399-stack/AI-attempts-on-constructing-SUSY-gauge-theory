"""Exact algebra fixture for weighted fast-source Schur bounds."""
from itertools import combinations
import sympy as s

def psd(a):
    return all(a.extract(j,j).det()>=0 for k in range(1,a.rows+1)
               for j in combinations(range(a.rows),k))
count=0
for a in (s.Rational(1,16),s.Rational(1,64),s.Rational(1,2592)):
    for w in (s.Rational(1,2), s.Rational(1),s.Rational(2)):
        for b in (-s.Rational(1,2),s.Rational(1,4),s.Rational(1,2)):
            wh=s.diag(4*a,w); sq=s.diag(s.sqrt(4*a),s.sqrt(w))
            inv=(wh-a*s.eye(2)+s.Matrix([[0,b],[-b,0]])).inv()
            metr=sq*inv*sq
            assert psd(4*s.eye(2)-metr.T*metr)
            cross=s.Matrix([b,-b])
            q=-a+(cross.T*inv*cross)[0]
            assert q>=-a
            assert (q+2*a)**2>=q*q
            count+=3
print(f"{count} exact weighted inverse and retained shift checks passed")
