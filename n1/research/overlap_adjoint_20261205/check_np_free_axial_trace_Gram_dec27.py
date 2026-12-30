"""Exact free curvature Gram using native donor Maxwell factor 4.
Strip pi and separation powers: <A_mu^a(x) A_nu^b(0)>=delta/ (pi^2 r^2).
Q_idx is index density (=4 times SU2 instanton number), P_action is
the donor local plaquette-action scalar per the stated normalization.
No interacting coefficient or continuum limit proof.
"""
import sympy as s
from itertools import combinations,product
pairs=list(combinations(range(4),2))
J=s.eye(4)
def eps(t):
    if len(set(t))!=4:return 0
    return (-1)**sum(t[i]>t[j] for i in range(4) for j in range(i+1,4))
# q stripped by 1/(2*pi²): Q_{F12 F34} coefficient +1/2, etc.
# For a symmetric quadratic matrix the off-diagonal entries are half that.
Q=s.zeros(6);P=s.eye(6)/8
for i,(a,b) in enumerate(pairs):
    for j,(c,d) in enumerate(pairs):
        Q[i,j]=s.Rational(eps((a,b,c,d)),4)
# cross color contractions give exactly factor 3.
def wick(A,C,B):
    return s.simplify(6*s.trace(A*C*B*C.T))
for n in [s.Matrix([0,0,0,1]),s.ones(4,1)/2,s.Matrix([s.Rational(3,5),s.Rational(4,5),0,0]),s.Matrix([s.Rational(1,3),s.Rational(2,3),s.Rational(2,3),0])]:
    assert (n.T*n)[0]==1
    H=-2*J+8*n*n.T
    C=s.zeros(6)
    for i,(mu,nu) in enumerate(pairs):
        for j,(ro,si) in enumerate(pairs):
            C[i,j]=-int(nu==si)*H[mu,ro]+int(nu==ro)*H[mu,si]+int(mu==si)*H[nu,ro]-int(mu==ro)*H[nu,si]
    assert wick(Q,C,Q)==-36
    assert wick(P,C,P)==9
    assert wick(Q,C,P)==0
assert wick(Q/4,C,Q/4)==s.Rational(-9,4) # instanton number is index/4, check normalization distinction
print("PASS: 12 orientation-independent exact free Wick Gram checks; Q_index Q_index = -36/pi^8 r^8, action-action = +9/pi^4 r^8, mixed zero")
