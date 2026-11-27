from fractions import Fraction as F
D=109+8
dim=sum((j+1)**2 for j in range(D+1))
assert dim==554659
assert F(96,14**2)<F(1,2)
C=2**129*dim
d0=F(1,864*C)
assert 216*2*C*d0==F(1,2)
B=F(1,2)*(d0*d0/145)**96
A=5184*C*4225*2**95
r=(F(2*A)/B).numerator
assert (F(2*A)/B).denominator==1
k=2*((r.bit_length()+2)//3)
assert k==20844
a=F(1,2**k)
assert a<=min(F(1,4225),d0*d0/144)
assert F(A,2**(3*k//2))<B/2
if k>=2: assert F(A,2**(3*(k-2)//2))>B/2
print("PASS exact Wilson-Pf sphere degree and majority event, strict signed denominator radius 2^-20844")

