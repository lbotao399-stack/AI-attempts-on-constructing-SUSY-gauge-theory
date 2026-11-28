from fractions import Fraction as F
from math import factorial
import json
# Exact I_m(8) series, including tail, no floating comparisons.
E=F(271829,100000); assert sum(F(1,factorial(j)) for j in range(13))+F(1,factorial(13))*F(14,13)<E

def Iup(m,k=40):
 S=lambda j:F(4**(2*j+m),factorial(j)*factorial(j+m))
 a=sum(S(j) for j in range(k+1))
 return a+S(k+1)/(1-F(16,(k+2)*(m+k+2)))
def upper(n):
 ratio=4*F(n+2,(n+1)**2)
 assert ratio<1
 return E**8*F((n+1)**2,4)*Iup(n+1)/(1-ratio)
assert upper(24)*648<F(1,20)
limits={32:8,40:15,48:24,64:42,80:62,128:130}
rows=[]
for n,k in limits.items():
 b=upper(n)
 assert 648*b*10**k<1
 rows.append(dict(n_ge=n,one_link_bound=float(b),all_648_bound=float(648*b),exact_upper_decade=k))
print(json.dumps(dict(geometry=dict(spatial_links=648,thermal_slabs=6),probability_bound=rows,all_648_n_ge_24=float(648*upper(24)))))
