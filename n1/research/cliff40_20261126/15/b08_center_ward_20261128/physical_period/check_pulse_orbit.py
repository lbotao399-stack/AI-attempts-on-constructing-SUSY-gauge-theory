"""Exact antiperiodic spin traces and time autocorrelations for the three-pulse fields."""
import sympy as sp
from check_flux import B, E, minus, plus, space, time


def correlations(n, early):
    t = n//3
    pulse = [sp.S.Zero]*n
    pulse[0] = pulse[t+2] = sp.S.One
    pulse[t-2] = early
    electric = [(v+pulse[i-1])/2 for i,v in enumerate(pulse)]
    return [sum(x*electric[(i+u)%n] for i,x in enumerate(electric))/n for u in (t-1,t,t+1)]


def check(n, mass):
    t = n//3
    s = sp.S.Half
    a = sp.Rational(5,2)+mass
    c = (a*a+sp.Rational(7,4))/(2*a)
    transfer = sp.zeros(n)
    for x in range(1,n):
        transfer[x,x-1] = 1
    transfer[0,-1] = -1
    j = (a*(2*c*sp.eye(n)-transfer-transfer.T)).inv()[:,0]

    def readout(sink,source,u,projection):
        column = (a*j[u]-j[u+1])*plus + (a*j[u]-j[u-1])*minus
        return -s*sp.trace(projection*sink*column*source)

    root = sp.chebyshevt(t-1,c)/sp.chebyshevt(t+1,c)
    assert 0 < root < 1
    for early,sign in ((root/2,1),(root,0),((root+1)/2,-1)):
        before,at,after = correlations(n,early)
        assert (before,at,after)==(early/(4*n),0,sp.Rational(1,4*n))
        rows = []
        for projection in (sp.eye(4), time):
            chi = readout(B,B,t,projection) + at*readout(E,E,t,projection)
            mixing = 0
            sup = 0
            for lag,weight in ((-1,before),(1,after)):
                mixing += sp.Rational(lag,2)*weight*readout(space[2],E,t+lag,projection)
                sup += sp.Rational(lag,2)*(readout(B*time,B,t+lag,projection) +
                                            weight*readout(E*time,E,t+lag,projection))
            rows.append((chi,mixing,sup))
        (c1,t1,s1),(c2,t2,s2) = rows
        assert sp.sign(s2*t1-s1*t2)==sign
        if sign==0:
            assert c1*t2-c2*t1>0


if __name__=='__main__':
    for n in (36,39,48):
        for mass in (-sp.Rational(1,2592),sp.S.Zero,sp.Rational(1,2592)):
            check(n,mass)
    print('27 exact pulse, mass and odds cases passed, including all nine prescribed zeros.')
