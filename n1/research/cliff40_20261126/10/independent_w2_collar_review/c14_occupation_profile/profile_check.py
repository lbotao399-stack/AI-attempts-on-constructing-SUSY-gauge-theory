from fractions import Fraction as Q
from math import comb
n=2
I=[[Q(i==j) for j in range(n)] for i in range(n)]
mul=lambda A,B:[[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
scale=lambda a,A:[[a*x for x in row] for row in A]
add=lambda A,B:[[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
t=Q(1,20)
u=2*(1-t*t-2*t)/(1+t*t); v=2*(1-t*t+2*t)/(1+t*t)
sp,sm=1/u,1/v
S=[[ (sp+sm)/2,(sp-sm)/2],[(sp-sm)/2,(sp+sm)/2]]
b=Q(4); off=(u*u-v*v)/2
H=[[Q(0),-off/b],[-off/b,Q(0)]]
B=scale(b,add(I,scale(-1,H)))
assert mul(B,mul(S,S))==I
P=[[Q(1),Q(0)],[Q(0),Q(0)]]
K=mul(S,mul(P,S))
assert K[0][1]!=0 and K[1][1]>0
P1=add(I,scale(-1,P))
K1=mul(S,mul(P1,S))
assert add(K,K1)==mul(S,S)
L=18; h=I; p=scale(0,I)
for j in range(L+1):
    p=add(p,scale(Q(comb(2*j,j),4**j),h)); h=mul(h,H)
approx=scale(1/b,mul(p,mul(P,p)))
r=abs(H[0][1])
cap=Q(2)/b*r**(L+1)/(1-r)**2
# Entrywise l1 cap validates this small example independently (it bounds the trace norm).
err=sum(abs(K[i][j]-approx[i][j]) for i in range(2) for j in range(2))
assert err<=cap
# A degenerate two-state active space may have distinct slopes; the average is not a bound.
slopes=(Q(0),Q(2)); avg=sum(slopes)/2
assert slopes[0]<avg<slopes[1]
print("exact local positive complement identity PASS, off-diagonal nonzero, tail",float(err),"<",float(cap),"active slopes",slopes)

