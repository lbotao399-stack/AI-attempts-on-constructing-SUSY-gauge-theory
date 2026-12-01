"""A period-preserving charged insertion with noncommuting physical currents."""
from fractions import Fraction as F
from itertools import product

# Physical and charged transfers in their own orthonormal eigenbases.
physical = (F(4,5), F(3,5))
charged = (F(9,10), F(1,2), F(2,3))
# These two orthonormal columns share an output; J* T_static J is nondiagonal.
J = ((F(3,5),F(-4,5)),(F(4,5),F(3,5)),(F(0),F(0)))
alpha = F(2,3)


def gram(j, i, k):
    return sum(J[n][i]*charged[n]**j*J[n][k] for n in range(len(charged)))


def run():
    assert all(gram(0,i,k) == (i==k) for i,k in product(range(2), repeat=2))
    aa = gram(1,0,0)-alpha*physical[0]
    bb = gram(1,1,1)-alpha*physical[1]
    assert aa > 0 and aa*bb > gram(1,0,1)**2 > 0
    left = [[F(1),F(2)],[F(-2),F(1)]]
    right = [[F(-1),F(1)],[F(2),F(3)]]
    cases = 0
    for n,u,j in ((30,10,2),(30,9,1),(30,11,3),(36,12,4)):
        a,b = u-2,n-u-2
        half = (b-j)//2
        assert b-j == 2*half
        for x,y in product((-1,0,1),repeat=2):
            if x == y == 0:
                continue
            cur = [[x*p+y*q for p,q in zip(lp,rp)] for lp,rp in zip(left,right)]
            mat = [[sum(J[h][k]*physical[k]**half*cur[i][k] for k in range(2))
                    for i in range(2)] for h in range(3)]
            def f(r):
                return sum(physical[i]**(a+j-r)*charged[h]**r*mat[h][i]**2
                           for i in range(2) for h in range(3))
            def p(s):
                return sum(physical[i]**(s-2)*physical[k]**(n-s-2)*cur[i][k]**2
                           for i,k in product(range(2),repeat=2))
            assert f(0) == p(u+j) and f(1) >= alpha*p(u+j-1)
            assert f(j)*p(u+j)**(j-1) >= (alpha*p(u+j-1))**j
            R = j+3
            assert a+j-R >= 0
            assert f(j)**R <= f(0)**(R-j)*f(R)**j
            cases += 1
    # Distinct columns and the two adjacent orders, from the same
    # positive one-slab excess. The matrix entries retain the original rational values.
    for x,y in product((-2,-1,1,2),repeat=2):
        lv, rv = (F(x),F(x*y-1)), (F(y+1),F(x-y))
        def excess(v,w):
            return sum(v[i]*(gram(1,i,k)-(alpha*physical[i] if i==k else 0))*w[k]
                       for i,k in product(range(2),repeat=2))
        assert excess(lv,rv)**2 <= excess(lv,lv)*excess(rv,rv)
        assert excess(lv,rv) == excess(rv,lv)
    return cases


if __name__ == '__main__':
    print('Exact period-preserving charged-current comparisons:', run())
