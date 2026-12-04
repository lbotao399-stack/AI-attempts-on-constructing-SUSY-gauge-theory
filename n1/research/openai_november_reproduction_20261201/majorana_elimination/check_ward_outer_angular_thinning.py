"""Re-optimize the three inner speeds after the passive gauge rotations."""
from fractions import Fraction as F
from math import factorial

def inner(t):
    def conditional(a):
        v=6*a/(6+7*t)
        h=(6*(1-2*a)-32*t*a/3)/(36+112*t/3)
        wilson=6*((1-2*a-h)**2+5*h*h)+12*(a-v)**2
        angular=12*a*a+6*h*h+F(7,4)*v*v-F(4,3)*(a-h)**2
        return wilson+8*t*angular,v,h
    origin=conditional(F(0))[0]
    plus=conditional(F(1))[0]
    minus=conditional(F(-1))[0]
    assert plus+minus-2*origin>0
    a=(minus-plus)/(2*(plus+minus-2*origin))
    C,v,h=conditional(a)
    assert 0<h<a and 0<v<a
    return C

def run():
    start,end=F(15,64),F(15,2048)
    sweeps=32768
    d=(start-end)/sweeps
    gain=0
    grid=10**13
    for j in range(sweeps):
        t=start-j*d
        C=inner(t)
        y=8*d/(C+8*(t-d))
        assert 0<y<1
        gain+=grid*4*(y-y*y/2)//1
    upper=F(346574,100000)
    assert sum(upper**j/factorial(j) for j in range(25))>32
    margin=F(gain,grid)-upper-2*start*F(13,10)
    assert gain == 40760853850022 and margin>F(1,10000)
    print('u=13/10, margin',margin,'gain integer',gain)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    run()
