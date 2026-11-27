from fractions import Fraction as Q
from math import factorial,comb
def H(j):return Q(comb(2*j+2,j+1),4**j*factorial(j)*factorial(j+2))
def F(j):return Q(1,4**j*factorial(j)*factorial(j+1))
J,N=31,19
g=H(J)*67**J
r=Q(67,(J+1)*(J+3))
d,gk=g/(1-r),2*J*g/(1-r*Q(J+1,J))
s=F(N)*64**N/sum(F(j)*64**j for j in range(N))
r=Q(16,(N+1)*(N+2))
u,uk=s/(1-r),2*N*s/(1-r*Q(N+1,N))
# V0 truncated >=H_30(A)>=1; all V_m and k absolute phase-coeff sums <= (100,1700)*V0
e=7*u*(1+u)**6*(100+d)**2+2*d*(100+d)*(1+u)**7
ek=7*((uk*(1+u)**6+48*u*(1+u)**5)*(100+d)**2+2*u*(1+u)**6*(1700+gk)*(100+d))+2*gk*(100+d)*(1+u)**7+2*d*(1700+gk)*(1+u)**7+112*d*(100+d)*(1+u)**7
# Normalize by full unprojected entry anchor: would add 10000*e0 and 396000*e0,
# but this packet always uses the explicitly fixed truncated Z00 normalization.
assert e<Q('3e-10') and ek<Q('3e-8')
# Relative to scalar anchor of each angular kernel, on normalized exact H. 
# ||QWP|| ≤1/8, ||QWQ||≤40/33 from log slope bound 7/40 and Var(z)=1/3.
a,b,c=Q(1,8),Q(40,33),Q(1,36)
assert 3*a*a > (Q(7,40)*b)**2
x,y=Q(1),Q(0)
for site in range(12):
 x,y=x+a*y,c*(a*x+b*y)
assert x-1<Q('0.005')
print('eps_v,eps_k',float(e),float(ek))
print('pure scalar endpoint far arc omitted angular absolute relative excursion budget',float(x-1))
