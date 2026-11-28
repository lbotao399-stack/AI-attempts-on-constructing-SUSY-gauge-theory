from fractions import Fraction as Q
from math import factorial
from itertools import combinations,product
from pathlib import Path
F=Q
sh=lambda x,i:tuple((u+(j==i))%6 for j,u in enumerate(x))
e=[((0,3,1,3),2),((5,3,1,3),2),((0,3,1,4),2)]
inc=[set() for _ in e]
for x in product(range(6),repeat=4):
 for a,b in combinations(range(4),2):
  p={(x,a),(sh(x,a),b),(sh(x,b),a),(x,b)}
  for i,k in enumerate(e):
   if k in p:inc[i].add((x,a,b))
assert [len(s) for s in inc]==[6]*3
assert inc[0]&inc[1]=={((5,3,1,3),0,2)} and inc[0]&inc[2]=={((0,3,1,3),2,3)} and not inc[1]&inc[2]
def slo(a,b,n=79):
 # Taylor through odd n is a global lower for exp(-x), by the signed Lagrange remainder.
 return sum((-24)**j*F(b**(3+2*j)-a**(3+2*j),factorial(j)*(3+2*j)) for j in range(n+1))
def tail(a,b):
 assert F(2,1)/F('3.14159')/48**3 < F('.0024')**2
 return F(7,11)*(1-b*b/6)**2*slo(a,b)/F('.0024')
obs=F('1.016')
native=Path('native-tight.log').read_text()
assert all('complement '+s in native for s in ('leaf-block','leaf-to-rest','rest-to-leaf'))
kb=F('.021')+2*F('.060')**2/(1-2*F('.074'))
eta=2*kb
pf=((1+eta)/(1-eta))**8
# P(θ>.25)≥ P_{48,I}(.25<θ<.60) uniformly even when its actual axis rotates with q7.
m=tail(F('.25'),F('.60'))
lower=m*m/(pf*obs)
print('radial tail lower',float(m),'eta',float(eta),'Pf max/min',float(pf),'both deep physical leaves',float(lower))
assert lower>F('.04')
# A much larger union event is at least one leaf beyond .25.  It is still a union of
# angular boxes independent of q7, with same-law cap concentration and Pf.
both_or=(2*m-m*m)/(pf*obs)
print('at least one deep physical leaf',float(both_or))
assert both_or>F('.17')
def expLowerX(x,n=6): return sum(x**j/factorial(j) for j in range(n+1))
def lower_mass(a,b):
 # positive correction to Gaussian from the first curvature terms of cos; uniformly increasing to .7
 assert 0<=a<b<=F('.7') and 48*(a**4/24-a**6/720)>=0
 return F(7,11)*(1-b*b/6)**2*slo(a,b)*expLowerX(48*(a**4/24-a**6/720))
def lower_by_bands(a,b):
 return sum(lower_mass(F(j,100),F(j+1,100)) for j in range(a,b))
m=lower_by_bands(25,70)/F('.0024')
print('refined certified centered deep tail lower',float(m))
assert m>F('.35')
both=m*m/(pf*obs)
either=(2*m-m*m)/(pf*obs)
print('refined physical support complement intersection & union',float(both),float(either))
assert both>F('.047') and either>F('.222')
k9=F('.013')+2*F('.048')**2/(1-2*F('.074'))
r9=((1+2*k9)/(1-2*k9))**4
near=F(2,1)/F('3.14159')*F('.04')**3/3/lower_by_bands(0,70)
upper=r9*obs*near
print('physical probability ninth cap alone upper',float(upper))
assert upper<F('.0078')
# No independence claim: individual bounds condition on the other leaf, then exact tower.
# Full q8-to-other < .064 by combined leaf blocks; q9-to-other .048 from exact directed replay.
def rank8(k):return ((1+2*k)/(1-2*k))**4
k8=F('.013')+2*F('.064')**2/(1-2*F('.074'))
a=m/(rank8(k8)*obs); b=m/(rank8(k9)*obs)
print('physical full-conditioning each leaf tail',float(a),float(b))
print('best strict same-law both or union',float(a*b),float(a+b-a*b))
assert a*b>F('.07525') and a+b-a*b>F('.47369')
assert F('.021')**2+F('.060')**2<F('.064')**2
assert ((1+F('.0039'))/(1-F('.0039')))**2<obs
