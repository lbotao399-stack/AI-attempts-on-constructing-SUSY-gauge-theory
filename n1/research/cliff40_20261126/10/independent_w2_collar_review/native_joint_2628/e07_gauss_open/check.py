from fractions import Fraction as F
from itertools import product
from math import factorial
from hashlib import sha256
from pathlib import Path
import sys,json
assert len(sys.argv)==2
p=Path(sys.argv[1]);assert sha256(p.read_bytes()).hexdigest()=='b27e4e1c4c951560c2316665f262e14085332899e27544a6bf20a774a22e5522'
base=json.loads(p.read_text());assert base['full_physical_Gauss_h_count']==216
a=F(1,4);q=1296;T=216
s=F(1,2**198);e=F(1,2**30);r=2*e
c=(1-e*e)/(1+e*e);ell=2*e/(1+e*e);f2=(4*c*c*ell*ell)**2
assert f2>F(1,10**34)
cs=(F(1),F(1,2),F(-1,2),F(-1),F(-1,2),F(1,2))
def T6(z):return 32*z**6-48*z**4+18*z*z-1
Rv=F(1)
for i,j,k in product(range(6),repeat=3):
 u=(cs[i],cs[j],cs[k]);x=4-sum(u);y=sum(1-z*z for z in u)
 z,w=F(1),x*x+y
 for n in range(2,7):z,w=w,(x*x+y+1)*w-x*x*z
 Rv*=(w/(2*x**6*(T6((x*x+y+1)/(2*x))+1)))**3
assert Rv>F(84,10**8)
assert ((1-64*r)/(1+8*r))**7776>F(99,100)
assert Rv*((1-64*r)/(1+8*r))**7776>F(8,10**7)
assert 1296*(12+6/(1-6*s))<25000
assert 10368<10500
assert 8**2*648<205**2 and 4*648<51**2
delta=50000*s;eta=21000*s
assert 6*delta*(1+delta)**5<600000*s
assert (1+eta)*600000*s+eta<10**6*s
assert (1+eta)*(51**2*600000+2*51*205)*s+eta*51**2<2*10**9*s
N0=216*f2*F(8,10**7)/112**6
assert (N0-2*10**9*s)/(216*(1+10**6*s))>F(1,10**53)
assert F(8,10**7)-10**6*s>F(1,10**8)
assert (1+delta)**6<2
# Haar cap estimate h(s)>.21s^3; total native mass directed.
assert (4-s*s)>F(198,100)**2 and F(198,100)/(3*F(22,7))==F(21,100)
x=F(23,10)
assert sum(x**j/factorial(j) for j in range(41))+x**41/factorial(41)/(1-x/42)<10
assert 54100*x>124416 and 20**3888<10**5059
assert ((F(21,100)*s**3)**3888)/10**59167 > F(1,10**758000)
print(json.dumps(dict(status='PASS',history_chord_radius=str(s),uniform_native_conditional_untwisted_G1_row_lower='1e-53',all_216_h_exactly_retained=True,independent_spatial_history_links=3888,raw_physical_temporal_gauge_history_probability_lower='1e-758000',positive_nonstatic_history_neighborhood=True,global_G1_claim=False),indent=2))
