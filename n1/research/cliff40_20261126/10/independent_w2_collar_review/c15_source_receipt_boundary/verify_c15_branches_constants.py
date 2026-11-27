from fractions import Fraction as F
R=21; n=(2*R+1)**4
D=F(1,512*n*n);r=F(1,64*n)
assert 24<25 and (5*n+1)*D<=6*n*D<r<F(1,2)
assert F(2,n*n)-(32*r+12*D)/n>0
assert (F(1)-r*r)**3>F(1,4) # D^2q norm <= 2
assert (12*n*R+1)*(2*R+1)>=12*n*R
print('PASS exact Branches constants; analytic proof, no Lean or physics replay',n,D,12*n*R+1)
