"""Exact checks of the cap-enhanced transfer and the three physical Ward cuts."""

from fractions import Fraction as Q
from math import comb


def cap_average(spin, area):
    return sum(Q((-1)**k*comb(spin,k)*comb(spin+k,k),k+1)*area**k
               for k in range(spin+1))


def check_spins():
    for j in range(1,33):
        for n in range(1,130):
            orders = list(range(n+2*j,n+2*j-2*min(n-1,2*j)-1,-2))
            assert sum(orders) == n*(2*j+1)
            if n >= 2*j+1:
                selected = [n-2*h for h in range(j//2+1)]
                assert all(d in orders and 2*d >= n for d in selected)
                assert sum(selected)/Q(n) >= Q(j+1,4)
            else:
                assert max(orders) <= 4*j
        for scale in (4,7,11):
            area = Q(1,scale*j*j)
            assert cap_average(j,area) >= 1-j*j*area >= Q(3,4)


def check_clocks_constants():
    for t in range(12,1001):
        n = 3*t
        assert n-t-2 == 2*(t-1)
        for s in (t-1,t+1):
            long = n-s-2
            assert long % 2 == 1 and long//2 >= 1
            assert 2*(long//2)+1+s-2+4 == n
    assert Q(3,4)**8/2048 >= Q(1,32768)
    assert Q(1,256)/64 >= Q(1,32768)
    assert Q(3,4)/(Q(9,2)+Q(16,5)*64) == Q(15,4186)
    for mean in (Q(1,9),Q(1,2),Q(1),Q(3,2)):
        def gate(x):
            return 1/(2*x*(2-x))
        assert (gate(mean-Q(1,10))+gate(mean+Q(1,10)))/2 >= gate(mean)


if __name__ == '__main__':
    check_spins()
    check_clocks_constants()
    print("4128 fusion sums and 96 exact cap averages passed")
    print("989 three-clock placements, both transfer constants and Jensen checks passed")
