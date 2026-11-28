from fractions import Fraction as F
from math import isqrt
def root_lo(a,M=10**19):return F(isqrt(a.numerator*M*M//a.denominator),M)
def root_hi(a,M=10**19):return root_lo(a,M)+F(1,M)
D=F('6.26967e-8')
D2=F('3.65278e-8')
for a in [D,D2]:
 for R in [F(1),F('1.01')]:
    b=root_lo(4*a/(5*R))
    print('D=',float(a),'R=',float(R),'nuclear RMS budget>',float(b))
    for delta in [F('.6'),F(2)]:
        w=delta/(1-F('.304')*delta)
        f=root_lo(b/w)
        assert F(5,4)*R*(w*f*f)**2<a
        print(' delta=',float(delta),'admissible aggregate Frob<',float(f))
# Best-case independent product scaling with six-open lower using previous rough source envelope.
f=F('.0247')
for delta in (F('.6'),F(2)):
 w=delta/(1-F('.304')*delta)
 assert F(5,4)*(w*f*f)**2>D
 print('old Frob alone cannot pay comparison bound, delta=',float(delta), 'cost',float(root_hi(F(5,4))*w*f*f))
g=F(1295,2592)
dx=F(8,10**8)
assert 12*dx/g**2<F(4,10**6)
ell=7776*(dx/g)/(1-dx/g)+F(8*6*426,10**8)
assert 2*ell< F('.01')/(1+F('.01')) # exp(2ell)<1.01
assert (root_lo(D/F('1.01'))-root_hi(F(5,4))*F(4,10**6))**2>F(5,10**8)
assert F(8,3*4**3)*F(5,10**9)**3>F(1,10**27)
assert 13/g<27 and 41472+3*7776==64800 and F(5,10**8)*F(1,10**(32400+27*426))>F(1,10**43910)
print('all-reflection-fixed native pressure strictly greater than 10^-43910')
