from fractions import Fraction as F
from math import factorial
N=36; V=N**4; Vs=N**3; A=4*V; M=3*(N-1)*Vs; delta=F(1,25920); Q=F(9,16)
def series(term,next_ratio,K):
    S=sum(term(k) for k in range(K+1))
    return S,S+term(K+1)/(1-next_ratio)
Elo,Ehi=series(lambda k:F(8**k,factorial(k)),F(8,50),48)
I0lo,I0hi=series(lambda k:F(16**k,factorial(k)**2),F(16,25**2),24)
I1lo,I1hi=series(lambda k:F(4*16**k,factorial(k)*factorial(k+1)),F(16,25*26),24)
assert I1lo/(4*Ehi)>F(33,1000)
assert I0hi/Elo<F(145,1000)
assert F(33,1000)**2>F(1,1000)
assert F(145,1000)**5<F(1,10**4)
assert (4/delta**2)**2<10**19
assert (3*Q/(4*A))**5<F(1,10**36)
assert 2**100<10**31
# For ln10>2.3 use exp(2.3)<10 with outward Taylor tail.
_,up=series(lambda k:F(23,10)**k/factorial(k),F(23,500),48)
assert up<10
assert (1-F(1,6*N*N))**6000>F(1,10)
lower_exp=F(2,N)+F(3,2)*M/V+8*(3+F(3,N))/F(23,10)+6*F(N-1,N)*F(31,100)+F(1,1000)
assert lower_exp<17
assert F(95,10)*V-F(72,10)*A-F(8,10)*M+10 < -F(216,10)*V
assert 20**3<10**4 and F(216,10)*V-4*V-1>F(175,10)*V
# Small exact AP temporal Chebyshev for p=pi, after removing matrix halves.
# det(2I-S-S^t)=4 for each AP cycle >=3.
for n in (3,4,6):
    mat=[[F(2 if i==j else -1 if abs(i-j)==1 else 1 if abs(i-j)==n-1 else 0) for j in range(n)] for i in range(n)]
    det=F(1)
    for i in range(n):
        p=mat[i][i]; det*=p
        for k in range(i+1,n):
            a=mat[k][i]/p
            mat[k]=[x-a*y for x,y in zip(mat[k],mat[i])]
    assert det==4
print("PASS same-law exact Bessel bounds, temporal AP sign and exponents", float(lower_exp), V//2)
