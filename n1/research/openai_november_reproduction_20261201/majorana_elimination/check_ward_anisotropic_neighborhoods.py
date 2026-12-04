"""Replay the exact temporal word, Wilson spin determinants and uniform scalar estimates."""
from fractions import Fraction as F

from sympy import Matrix, factor, symbols


def word_check():
    z = [0,1,1,0,0,-1,-1,0]
    w = [1,1,-1,-1,-1,-1,1,1]
    checked = 0
    for t in range(12,421):
        q = (t-1)//8
        tail = [0]*(t-8*q)
        for signs in ((1,1,1),(1,1,-1)):
            field = [s*x for s in signs for x in z*q+tail]
            n = len(field)
            assert max(abs(field[(i+1)%n]-field[i]) for i in range(n)) == 1
            clover = [field[(i+1)%n]-field[i-1] for i in range(n)]
            assert clover == [s*x for s in signs for x in w*q+tail]
            block_sum = sum(s*signs[(i+1)%3] for i,s in enumerate(signs))
            assert block_sum == (3 if signs[-1]==1 else -1)
            for shift in (-1,0,1):
                value = sum(v*clover[(i+t+shift)%n] for i,v in enumerate(clover))
                assert value == block_sum*(8*q if shift==0 else 4*q-1)
                checked += 1
    print('integer clover autocorrelations checked',checked)


def spin_check():
    # The first pair is undifferentiated. The clover autocorrelation in its
    # central time slice can differ from the common value in the two neighbors.
    magnetic, center, adjacent, backward, forward, slope = symbols('B X0 X1 b f kappa')
    c = Matrix([2*(magnetic**2+center)*(backward-forward),
                2*(magnetic**2-center)*(backward+forward)])
    mixing = Matrix([2*slope*adjacent*(backward-forward),
                     -2*slope*adjacent*(backward+forward)])
    current = Matrix([2*slope*(magnetic**2+adjacent)*(forward-backward),
                      -2*slope*(magnetic**2-adjacent)*(backward+forward)])
    common = 8*adjacent*magnetic**2*(forward**2-backward**2)
    assert factor(mixing.row_join(current).det()-slope**2*common)==0
    assert factor(c.row_join(mixing).det()-slope*common)==0
    plus = 2*(magnetic**2*backward-center*forward)
    minus = 2*(magnetic**2*forward-center*backward)
    plus_prime = -2*slope*(magnetic**2*backward+adjacent*forward)
    minus_prime = 2*slope*(magnetic**2*forward+adjacent*backward)
    wronskian = -2*(plus*minus_prime+minus*plus_prime)
    assert factor(wronskian-8*slope*magnetic**2*(center+adjacent)*(forward**2-backward**2))==0
    print('both original determinant identities checked')


def periodic_words():
    words = ([0,1,1,0,0,-1,-1,0], [0,1,0,0,1,0,0,0])
    for t in range(12,421):
        q = (t-1)//8
        for which, word in enumerate(words):
            field = word*q + [0]*(t-8*q)
            clover = [field[(j+1)%t]-field[j-1] for j in range(t)]
            assert sum((v-field[j-1])**2 for j,v in enumerate(field)) == 4*q
            middle = sum(v*v for v in clover)
            adjacent = sum(v*clover[(j+1)%t] for j,v in enumerate(clover))
            assert (middle, adjacent) == ((8*q,4*q-1),(4*q,-q))[which]
            assert middle+adjacent >= 3*q
            # Exact reindexing in a nonconstant test kernel on the temporal circle.
            probe = [(j*j+3*j)%17 for j in range(t)]
            raw = sum(v*(clover[(j+1)%t]-clover[j-1])*probe[j]
                      for j,v in enumerate(clover))
            shifted = sum(v*clover[(j+1)%t]*(probe[j]-probe[(j+1)%t])
                          for j,v in enumerate(clover))
            assert raw == shifted
    print('both periodic words have equal action and opposite adjacent correlations')


def constants():
    d = F(1,2592)
    c = F(1,100)
    low,high = F(499,100),F(501,100)
    # sin(theta)/d >= low - high^3*d^2/6, sin(theta) <= high*d.
    assert 2*(low-high**3*d*d/6)-8*c*d > 4*(2+4*high*d)
    # (exp(y)-1) <= y/(1-y) and -log(1-d) <= d/(1-d).
    assert F(5,2)/(1-F(5,4)*d) < F(13,5)
    assert F(5,4)-1/(1-d) > F(1,5)
    assert high**2/2+F(1,50)+48*c < 14
    assert 56*d**2 < F(1,100000)
    assert -3 + F(9,2) == F(3,2)  # b²=d, three off-tree links per site
    assert -12 + F(9,2) == -F(15,2)  # smaller deterministic section
    print('fixed-endpoint one-history excess over 3 below 1/100000')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    word_check()
    periodic_words()
    spin_check()
    constants()
