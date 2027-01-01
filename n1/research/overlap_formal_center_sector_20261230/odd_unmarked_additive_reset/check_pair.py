"""Exact minor signs, blocked axial slope and cell crossings.

The finite covariance is a coupled diagnostic, not a fitted history.
"""
import json
from itertools import product
from sympy import I, Matrix, Rational as Q, symbols, Poly, conjugate, eye, expand, cancel


def slope(l):
    # z=exp(i p/l), t=z**l. Multiplication by (t-1) removes the
    # X_1 pole before averaging over z times every l-th root.
    z, t = symbols("z t")
    num = (sum(z**i for i in range(l)))**9*(z+1)
    laurent = Poly(num,z).as_dict()
    shift = 4*(l-1)
    f = sum(a*t**((k-shift)//l) for (k,),a in laurent.items()
            if (k-shift)%l==0)/l**8
    assert f.subs(t,1) == 2
    h = cancel(-f*(t-1)/((t-1)**2-f**2))
    assert h.subs(t,1) == 0 and I*h.diff(t).subs(t,1) == I/2
    return str(I*h.diff(t).subs(t,1))


def crossing(l,n):
    c = (l-1)//2
    count = 0
    for x in range(-c,n*l-c):
        r=(x+c)%l-c
        nr=(x+1+c)%l-c
        hop = int(r==c)
        assert r+1-nr == l*hop
        parent=(x+c)//l
        assert int(x+1==n*l-c) == hop*int(parent==n-1)
        count += hop
    assert count*l**3 == n*l**3
    return count*l**3


def exterior(D):
    # p0,p1,h1,h0
    total = 0
    for i,j,k,l in product(range(2),repeat=4):
        order = (i,3-j,k,3-l)
        if len(set(order))<4:
            continue
        sign=(-1)**sum(a>b for r,a in enumerate(order) for b in order[r+1:])
        total += sign*D[i,j]*D[k,l]
    return expand(total/2)


def pair(a,b):
    return Matrix([[a,b],[-conjugate(b),conjugate(a)]])


def test():
    a,b,c,d = symbols('a b c d',real=True)
    assert exterior(pair(a+I*b,c+I*d)) == a*a+b*b+c*c+d*d
    # Three independent real signs realize the desired covariance exactly.
    root = Matrix([[2,1,0],[-1,2,1],[1,0,2]])/3
    cov = root*root.T
    assert (cov-eye(3)/9).is_positive_definite
    left = Matrix([[1+I,2*I,1]])
    right = Matrix([[3-I,-I,2+I]])
    mean = pair(3+I,1-I)
    z = 0
    for bits in product([-1,1],repeat=3):
        xi = root*Matrix(bits)
        z += exterior(mean + pair((left*xi)[0],(right*xi)[0]))
    connected = expand(z/8-exterior(mean))
    assert connected == expand((left*cov*left.H+right*cov*right.H)[0])
    assert connected >= Q(2,9)
    assert connected != expand((left*left.H+right*right.H)[0])
    return str(connected)


if __name__ == "__main__":
    print(json.dumps(dict(slope={str(l):slope(l) for l in (3,9)},
                          crossing={str(l):crossing(l,32) for l in (3,9,27)},
                          connected=test()),sort_keys=True,separators=(",",":")))
