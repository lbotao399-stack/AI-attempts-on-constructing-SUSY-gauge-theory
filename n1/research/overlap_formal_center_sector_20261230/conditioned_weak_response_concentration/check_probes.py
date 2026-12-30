"""Exact local algebra checks of W1-W12. The fixtures are not gauge fields."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial

import sympy as s


def check_border():
    # Quaternionic data via the complex two-dimensional representation.
    # One hard pair, two soft pairs, and two exact zero-output pairs.
    t = s.symbols("t", real=True)
    I = s.eye(2)
    J = s.Matrix([[0,1],[-1,0]])
    zero = s.zeros(2)
    soft = s.eye(4)/1000
    J6 = s.diag(J,J,J)
    J10 = s.diag(J,J,J,J,J)
    J4 = s.diag(J,J)
    b = J.row_join(zero)
    c = J.col_join(zero)
    # With zero first jet, hard leakage CREATES a second line
    # even when the direct quadratic border has only one line.
    cases = [
        (s.Rational(1,2),t*b,t*c,s.zeros(4),s.diag(zero,I)),
        (s.Rational(1,2),t*b,-t*c,s.zeros(4),s.diag(2*I,I)),
        (s.Rational(1,2),t*b,t*c,J4/100,s.diag(zero,I)),
        (s.Rational(1,10),t*b,-t**2*c,s.diag(I/20,zero),s.eye(4)),
    ]
    out = []
    for h,B,C,P,H in cases:
        Z = t*P+t**2*H
        full = (h*I).row_join(B).col_join(s.zeros(4,2).row_join(soft)).col_join(
            C.row_join(Z))
        assert J10*full.conjugate()==full*J6
        F0 = full.subs(t,0)
        assert F0.H*F0 == s.diag(h**2*I,soft**2)
        T = s.zeros(6,10)
        T[:2,:2] = I/h
        U = 1+1/h
        F1 = full.diff(t).subs(t,0)
        F2 = full.diff(t,2).subs(t,0)/2
        M = (F2-F1*T*F1)[6:,2:]
        assert J4*M.conjugate()==M*J4
        border = (h*I).row_join(B).col_join(C.row_join(Z))
        schur = Z-C*B/h
        poly = s.Poly(border.det(method="berkowitz")/h**2,t)
        assert poly==s.Poly(schur.det(method="berkowitz"),t)
        assert schur.diff(t,2).subs(t,0)/2==M
        d8 = poly.nth(8)
        if not any(P):
            assert d8==M.det()
        assert abs(d8-M.det()) <= 100*sum(map(abs,P))*U**4
        out.append((H.det(),M.det(),d8))
    assert out[0]==(0,4,4) and out[1]==(4,0,0)
    assert out[3]==(1,1,0)  # Nonzero first jet can cancel degree eight.
    return out


def check_hard_terms():
    # All positive column orders in the proof of W11, including
    # contributions from a moving hard determinant.
    cases=0
    for j in product(range(1,6),repeat=4):
        a=8-sum(j)
        if a>=0:
            assert a+sum(d-1 for d in j)==4
            assert min(j)==1 or (j==(2,2,2,2) and a==0)
            cases+=1
    assert cases==comb(8,4)
    x=s.symbols("x")
    ratio=(1+x+3*x**2)**2
    d=(x/100+x**2)**2*(x**2)**2
    assert s.Poly(ratio*d,x).nth(8)==1+s.Rational(4,100)+s.Rational(7,10000)
    return cases


def support():
    # Degree eight can use eight different links, even from two
    # purely quadratic quaternion lines with a constant hard block.
    v=s.symbols("a0:8")
    q=s.Poly((v[0]*v[1]+v[2]*v[3])**2*(v[4]*v[5]+v[6]*v[7])**2,*v)
    assert q.coeff_monomial((1,)*8)==4
    b=[Q(1,j+2) for j in range(8)]
    for powers,coeff in q.terms():
        J=[j for j,p in enumerate(powers) if p]
        assert len(J)<=8 and sum(powers)==8
        k=min(b[j] for j in J)
        weight=Q(1)
        for j,p in enumerate(powers):
            weight*=b[j]**p
        assert weight<=k
    return len(q.terms())


def inverse_paths():
    # Exact velocity discount on open chains and cyclic trace words.
    weights = [Q(1,2),Q(1,3),Q(1,10)]  # square roots of |u_e|
    price = [[2,3,5],[1,4,5],[5,7,99]]
    M = max(weights[i]*weights[j]*price[i][j] for i,j in product(range(3),repeat=2))
    count=0
    for n in range(1,9):
        for word in product(range(3),repeat=n):
            first,last=word[0],word[-1]
            bare=weights[first]**2
            bounded=Q(1)
            for i,j in zip(word,word[1:]):
                bare*=price[i][j]*weights[j]**2
                bounded*=weights[i]*price[i][j]*weights[j]
            assert bare == weights[first]*bounded*weights[last]
            assert bare <= M**(n-1)
            assert bare*price[last][first] <= M**n
            count+=1
    return count


def rates():
    for j in range(1,9):
        delta=sum((-1)**(j-r)*comb(j,r)*Q(r,j)**j for r in range(j+1))
        assert delta==Q(factorial(j),j**j)
    for h,loss in [(0,Q(31,80)),(1,Q(211,80))]:
        assert Q(9,8)*(2*(2+h)-Q(1,10))-4==loss
    assert Q(1,40)*2-Q(1,25)==Q(1,100)
    assert Q(1,50)<Q(1,40)
    return 8,2


print("W1-W12 border (direct, Schur, eighth), orders, supports, paths, rates",
      check_border(),check_hard_terms(),support(),inverse_paths(),rates())
