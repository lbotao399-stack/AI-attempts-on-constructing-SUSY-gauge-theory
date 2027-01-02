from fractions import Fraction as F
from math import factorial, comb
from itertools import product
# exact original factorial regroup for repeated numbered occurrences,
# two distinct physical reps, with distinct labels A/B.
checks=0
for n,m in product(range(8),repeat=2):
    for ws in product([F(1,3),F(1,2),F(2,3)],repeat=4):
        a,b,c,d=ws
        for i in range(n+1):
            for j in range(m+1):
                # i A occurrences, j B occurrences assigned to rep zero
                lhs=F(comb(n,i)*comb(m,j),factorial(n)*factorial(m))*a**i*b**(n-i)*c**j*d**(m-j)
                rhs=a**i*b**(n-i)*c**j*d**(m-j)/(
                    factorial(i)*factorial(n-i)*factorial(j)*factorial(m-j))
                assert lhs==rhs
                # distinguish a rooted occurrence in the rep-zero group
                if i:
                    assert lhs*i == a*(a**(i-1)*b**(n-i)*c**j*d**(m-j)/(
                    factorial(i-1)*factorial(n-i)*factorial(j)*factorial(m-j)))
                checks+=1
# finite Gaussian radial exact polynomial bound for fixed marked order
for dd in range(1,50):
    for q in range(13):
        for K in [F(1,3),F(1),F(5,2)]:
            moments=[F(1)]
            for j in range(1,q+1): moments.append(moments[-1]*(dd+2*j-2))
            exact=sum(comb(q,j)*K**j*moments[j] for j in range(q+1))
            assert exact<=(1+K*(dd+2*q))**q
            checks+=1
print('PASS',checks,'exact multinomial rooted-count and Gaussian fixed-degree checks')
