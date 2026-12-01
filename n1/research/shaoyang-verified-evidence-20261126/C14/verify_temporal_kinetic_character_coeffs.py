"""Exact SU(2) Haar character vs Bessel coefficient check."""
from fractions import Fraction as F
from math import factorial, comb
def moment(power):
    if power%2: return F(0)
    k=power//2
    return F(comb(2*k,k),(k+1)*4**k)
def u_next(cur, prev):
    out=[0]+[2*x for x in cur]
    for i,x in enumerate(prev): out[i]-=x
    return out
ncheck=0
prev,cur=[],[1]
for n in range(15):
    for p in range(33):
        transform=sum(c*moment(p+i) for i,c in enumerate(cur))/((n+1)*factorial(p))
        k=(p-n)//2
        expected=F(1,2**p*factorial(k)*factorial(n+1+k)) if p>=n and (p-n)%2==0 else F(0)
        assert transform==expected and transform>=0,(n,p)
        ncheck+=1
    prev,cur=cur,u_next(cur,prev)
print(f'PASS: {ncheck} exact SU(2) Haar/Taylor coefficients through spin 7 and degree 32; no physical trace evaluated')
