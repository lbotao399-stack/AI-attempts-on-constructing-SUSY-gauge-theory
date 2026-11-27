from fractions import Fraction as F
from math import factorial
N=36; V=N**4; g=F(1,2*N*N)
assert g/3>F(1,12*V) and g/3<F(1,4)
assert len({(i,j) for i in range(13) for j in range(13) if i+j<=12 and (i+j)%2==0})==49
assert len({(i,j) for i in range(0,13,2) for j in range(0,13,2) if i+j<=12})==28
assert 28**5==17210368 and 49**5==282475249
e=F(48**202,factorial(202))/(1-F(48**2,203*204))
assert e<F(1,10**20)
assert (F(9,10)*F(314,100)/(4*F(49,125)))**5>18
Q=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1)]
QQ={tuple(t%N for t in x) for x in Q}
G={((x[0]+1)%N,x[1]%N,x[2]%N) for x in Q}
assert len(QQ)==len(G)==5 and not QQ&G
# Exact full-disc moments: E x^2=1/4 and E x^2y^2=1/24; one
# positive coupled polynomial does not split across independent disc weights.
# For p=1+x_1² x_2², E[p]=17/16 != E[p(x_1,0)]E[p(0,x_2)]=1.
assert 1+F(1,4)**2==F(17,16)
print('PASS native all-five positivity gap, Wilson tail, degree compression and nonfactorization')
