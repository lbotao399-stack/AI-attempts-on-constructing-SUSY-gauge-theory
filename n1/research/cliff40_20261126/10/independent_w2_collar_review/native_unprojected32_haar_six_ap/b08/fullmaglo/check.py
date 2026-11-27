from fractions import Fraction as F
from math import factorial,log10
import json
def bessel(n,last=48):
 terms=[F(4**(n+2*j),factorial(j)*factorial(n+j)) for j in range(last+1)]
 r=F(16,(last+1)*(n+last+1));return sum(terms),sum(terms)+terms[-1]*r/(1-r)
b0l,b0h=bessel(1)
b1l,b1h=bessel(2)
assert b1l/b0h>F(4,5)
ex=sum((F(8**j,factorial(j)) for j in range(65)),F())+F(8**64,factorial(64))*F(8,65)/(1-F(8,65))
assert ex <3000 and b0l>375 and F(11,4)**2<8
g2=sum((l+1)**2*(bessel(l+1)[1]/b0l)**2 for l in range(21))
term=lambda l:(l+1)**2*F(4**l,factorial(l+1))**2
# term(l+1)/term(l)=16/(l+1)^2 for this simple bound.
assert F(16,22**2)<F(1,2)
g2+=2*term(21)
assert g2<11 and 11**2<2**7
rows=[]
for k in (F(0),F(1),F(32),F(73,3)):
 g=k/(k+4); gp=4/(k+4)**2
 if k: assert 1-g*g-3*g/k-gp==5*k/(k+4)**2
assert F(2,36)/4==F(1,72) and 3*F(1,72)==F(1,24)
for N in (18,36):
 V=N**3; n=6*V; eta=F(1,12*N**4)
 assert n*eta==F(1,2*N) and 4*(7+eta)<32
 A=180*V+9
 assert 12/(1-eta)<16
 S=33*V//2
 assert S%2==0
 R=A+S//2+3
 U=2*A+(N-4)*R+S+1
 rows.append(dict(N=N,Vs=V, source_HS_lower_exponent_2=A,S2_bits=S,cutoff_exponent_2=R,
    trace_lower_bound="2^(-%d)"%U,log10_lower_display=-U*log10(2),
    exact_full_law_analytic=True,actual_trace_numerical_measured=False))
print(json.dumps(dict(kinetic_link_S2_upper_display=float(g2),weighted_normalized_spatial_Haar_source_seed_lower="1/24", rows=rows),indent=2))
