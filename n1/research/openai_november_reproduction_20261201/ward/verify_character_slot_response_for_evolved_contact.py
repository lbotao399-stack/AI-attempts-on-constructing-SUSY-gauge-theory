from math import factorial as fac
from fractions import Fraction as Q

def coeff(l,n):
 if l>n or (n-l)%2: return Q(0)
 return Q(1, 2**n * fac((n-l)//2) * fac((n+l)//2+1))

ct=0
for seed in range(7):
 b=[Q(((l+7)*(seed+1))**2+2*seed, (l+1)*(l+2)) for l in range(35)]
 a=[sum(b[l]*coeff(l,n) for l in range(n+1)) for n in range(35)]
 bp=[]
 for n,an in enumerate(a):
    bp.append(2**n*fac(n+1)*(an-sum(bp[l]*coeff(l,n) for l in range(n))))
    assert bp[n]==b[n]
    ct+=1
 for n in range(2,34):
    # coefficient identity at degree n-2 before specializing β
    lhs=coeff(seed,n-2)-n*(n-1)*coeff(seed,n)
    rhs=-seed*(seed-1)*coeff(seed,n)+3*coeff(seed+1,n-1)
    assert lhs==rhs
    ct+=1
print(f'{ct} exact triangular character inversions and differentiated contact coefficients')
