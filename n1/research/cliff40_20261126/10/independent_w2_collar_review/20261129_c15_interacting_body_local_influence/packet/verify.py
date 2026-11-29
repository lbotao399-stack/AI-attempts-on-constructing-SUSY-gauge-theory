from fractions import Fraction as F
from math import factorial
w=F(1,3000)
expected=[1,30,180,120]
actual=[factorial(6)//(factorial(6-2*j)*factorial(j)) for j in range(4)]
assert actual==expected
z=sum(v*w**i for i,v in enumerate(actual))
assert 30*w==F(1,100) and z>1
assert z**128==(z**64)**2
print('12-component Gaussian quartic: coefficients',actual,'rooted norm',30*w,'single-site factor',z)
q=F(1,3)
gamma=F(2,7)
seq=[gamma*q**j for j in range(12)]
assert sum((j+1)*v for j,v in enumerate(seq))==sum(sum(seq[m:]) for m in range(len(seq)))
assert sum((j+1)*v for j,v in enumerate(seq))<gamma/(1-q)**2
print('exact weighted-tail identity and uniform geometric majorant',gamma/(1-q)**2)

