from fractions import Fraction as F
d=F(1,10**7)
rho=100*8*d
n=864
eta=n*rho
lo=(1-F(1,16))**2*(1-eta)
hi=1/(1-eta)
cancel=(hi-lo)/(2*lo)
aligned=3-hi/lo/4
assert cancel<F(4,25) and aligned>F(267,100)
assert F(1,1)+F(3257,10**7)<aligned
print("weight lo/hi",float(lo),float(hi),"cancel abs max",float(cancel),"aligned min",float(aligned))
