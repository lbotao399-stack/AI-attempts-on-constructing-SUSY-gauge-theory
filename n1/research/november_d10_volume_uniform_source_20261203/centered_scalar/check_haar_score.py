"""Exact Haar score and native AP one-link gluino mass-derivative checks."""
from itertools import product
from math import comb
import sympy as s


def haar_moment(n):
    if n < 0 or n % 2:
        return s.Integer(0)
    j = n // 2
    return s.Rational(comb(2*j, j), (j+1) * 4**j)


def casimir_test():
    # For u=tr_fund(U)/2, Pauli-generator Casimir is (1-u²)f''-3uf'.
    def pair(i, j):
        return j*(j-1)*haar_moment(i+j-2) - j*(j+2)*haar_moment(i+j)
    for i, j in product(range(15), repeat=2):
        assert pair(i, j) == pair(j, i)
    print("225 exact SU(2) Haar Casimir pairings; both integration-by-parts identities use this adjointness")


def thermal_link_test(mass):
    # Flat N_space=2 in each direction, N_time=4, one varied temporal link.
    # All spatial sines vanish; the two temporal spin eigenspaces each have rank 2.
    n = 4
    time_shift = s.zeros(n)
    for i in range(n-1):
        time_shift[i, i+1] = 1
    time_shift[-1, 0] = -1
    assert time_shift**4 == -s.eye(4)
    gen = s.Matrix([[0,-2,0],[2,0,0],[0,0,0]])
    h = hp = s.Integer(0)
    curv = derivative = s.Integer(0)
    for spin, shift in ((-1,time_shift), (1,time_shift.T)):
        s0 = s.zeros(2)
        s02 = s.zeros(2)
        for j in range(4):
            B = 1+mass+2*j
            free = (B*s.eye(n)-shift).inv()
            for i,k in product(range(2),repeat=2):
                s0[i,k] += s.Rational(comb(3,j),8)*free[i,k]
                s02[i,k] += s.Rational(comb(3,j),8)*(free**2)[i,k]
            if spin==-1:
                h -= s.Rational(comb(3,j),8)/(B**4+1)
                hp += s.Rational(comb(3,j),8)*4*B**3/(B**4+1)**2
        g = s.kronecker_product(s0, s.eye(3))
        g2 = s.kronecker_product(s02, s.eye(3))
        marked = s.zeros(2)
        marked[0,1] = int(spin==-1)
        marked[1,0] = int(spin==1)
        first = s.kronecker_product(spin*marked, gen)
        second = s.kronecker_product(-marked, gen**2)
        # Majorana half and physical spin multiplicity two cancel.
        curv += s.trace(g*second - g*first*g*first)
        derivative += (1+mass)*s.trace(-g2*second + 2*g2*first*g*first)
    assert curv == 16*h*(1+h)
    assert derivative == 16*(1+mass)*hp*(1+2*h)
    assert derivative > 0
    return float(3*derivative)


if __name__ == '__main__':
    casimir_test()
    for m in (s.Rational(1,2592),s.Rational(1,5184)):
        print(f"true AP 2^3 x 4 thermal link, m={m}: exact native trace derivative agrees with"
              f" 48 x h'(1+2h), numerical value {thermal_link_test(m):.10f}")
