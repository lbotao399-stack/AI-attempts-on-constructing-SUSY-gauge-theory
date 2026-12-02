"""Enclose shifted Gauss nodes and weights with rational Legendre recurrences."""
from fractions import Fraction as F
import math
import sys
from mpmath import mp


def polynomial(n, x):
    previous, current = F(1), x
    for j in range(2,n+1):
        previous,current=current,((2*j-1)*x*current-(j-1)*previous)/j
    return current, n*(previous-x*current)/(1-x*x)


def write(n):
    mp.dps = 70
    nodes, _ = mp.gauss_quadrature(n,'legendre')
    previous = F(-1)
    for x in nodes:
        base = F(int(mp.floor(x*2**84)),2**84)
        low, high = base, base+F(1,2**84)
        p, dp = polynomial(n, low)
        assert previous < low < high < 1 and p*polynomial(n,high)[0] < 0
        previous=high
        # Markov applied twice to sup |P_n|<=1 on [-1,1].
        change=F(n**4,2**84)
        d0,d1=abs(dp)-change, abs(dp)+change
        assert d0>0
        w0=1/((1-min(abs(low),abs(high))**2)*d1**2)
        w1=1/((1-max(abs(low),abs(high))**2)*d0**2)
        assert low*high>0
        print(*(f.hex() for f in [
            math.nextafter(float((1+low)/2),-math.inf),
            math.nextafter(float((1+high)/2),math.inf),
            math.nextafter(float(w0),-math.inf),
            math.nextafter(float(w1),math.inf)]))


if __name__=='__main__':write(int(sys.argv[1]))
