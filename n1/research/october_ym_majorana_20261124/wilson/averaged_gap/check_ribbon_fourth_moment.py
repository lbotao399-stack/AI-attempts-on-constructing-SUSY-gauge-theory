"""Check the ordered strip decomposition and the entropy exponents over rationals."""
from fractions import Fraction as F
from functools import reduce

ONE = (1,0,0,0)


def multiply(p, q):
    a,b,c,d = p
    e,f,g,h = q
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def product(path):
    return reduce(multiply, path, ONE)


def inverse(p):
    a,b,c,d = p
    return (a,-b,-c,-d)


def norm_squared(p):
    return sum(x*x for x in p)


def check_strips():
    rot = (F(3,5),F(4,5))
    units = [(rot[0],rot[1],0,0),(rot[0],0,rot[1],0),(rot[0],0,0,rot[1]),
             (F(1,2),F(1,2),F(-1,2),F(1,2))]
    bottom = [units[(i*i+i//3)%4] for i in range(16)]
    top = [units[(3*i+i//2+1)%4] for i in range(16)]
    rung = [units[(i+i//3+2)%4] for i in range(17)]
    def rectangle(i,j):
        return product([product(bottom[i:j]),rung[j],inverse(product(top[i:j])),inverse(rung[i])])
    counts = 0
    for i in range(16):
        for j in range(i+1,17):
            big = rectangle(i,j)
            leaves = []
            for n in range(i,j):
                prefix = product(bottom[i:n])
                leaves.append(product([prefix,rectangle(n,n+1),inverse(prefix)]))
            assert product(reversed(leaves)) == big
            assert norm_squared(big) == 1
            for k in range(i,j+1):
                prefix = product(bottom[i:k])
                assert product([prefix,rectangle(k,j),inverse(prefix),rectangle(i,k)]) == big
                counts += 1
    return counts


def check_exponents():
    gamma = F(1,12)
    for _ in range(20):
        h = gamma/2
        a = (F(1,2)+h)/3
        assert h < F(1,20) and 3*h < 1 and h <= a < F(1,4)
        assert 2*a-h-F(1,2) == -a
        assert a-F(1,20) > a/2 and F(1,2)+h/2-a-F(1,20) > a/2
        assert a/2 == (1+gamma)/12 and gamma < a/2 < F(1,11)
        gamma = a/2

    a = F(1,6)
    for n in range(20):
        # Strictly admissible h and q approach their limiting updates.
        slack = (F(1,5)-a)/100
        h = a-slack
        q = 4+1/slack
        theta = (q-4)/(2*(q-2))
        new_a = (F(1,2)+h*theta)/3
        assert 0 < h < a < new_a < (1+a)/6 < F(1,5)
        assert 2*new_a-h*theta-F(1,2) == -new_a
        assert F(1,2)+h*theta/2-new_a-F(1,20) > new_a/2
        a = new_a
    assert a > F(1999999,10000000)


def check_static_moments():
    # J has orthonormal columns, with different physical and charged spectra.
    jmat = ((F(3,5),F(0)),(F(4,5),F(0)),(F(0),F(5,13)),(F(0),F(12,13)))
    physical = (F(7,8),F(3,4))
    charged = (F(9,10),F(3,5),F(17,20),F(5,8))
    n = 18
    z = sum(x**n for x in physical)
    def loop(j):
        return sum(lam**(n-j)*mu**j*jmat[b][i]**2
                   for i,lam in enumerate(physical) for b,mu in enumerate(charged))/z
    assert loop(0) == 1 and 0 < loop(1) < 1
    for j in range(1,n):
        assert loop(j) >= loop(1)**j >= 1-j*(1-loop(1))


if __name__ == '__main__':
    check_static_moments()
    check_exponents()
    print('Exact ordered strip splits:', check_strips())
    print('Twenty exact fourth-moment and quadratic-entropy iterations verified.')
