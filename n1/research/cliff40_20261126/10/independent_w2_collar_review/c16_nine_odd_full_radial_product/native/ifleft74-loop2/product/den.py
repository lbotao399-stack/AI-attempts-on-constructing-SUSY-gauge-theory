from pathlib import Path
from fractions import Fraction as Q
from math import comb
from decimal import Decimal,getcontext
getcontext().prec=40
def mp(a,b):
 n,m=len(a)-1,len(b)-1
 return [sum(a[i]*b[k-i]*Q(comb(n,i)*comb(m,k-i),comb(n+m,k)) for i in range(max(0,k-m),min(n,k)+1))for k in range(n+m+1)]
D=[Q(1)]; R=[Q(1)]
for _ in range(72):D=mp(D,[Q(5,4),Q(2),Q(5)])
for _ in range(24):R=mp(R,[Q(10,9),Q(11,9),Q(13,9)])
A=[sum(Q(comb(6,j)*comb(i,2*j),comb(12,2*j)) for j in range(i//2+1)) for i in range(13)]
print(' '.join(str(Decimal(x.numerator)/Decimal(x.denominator)) for x in D+R+A))
