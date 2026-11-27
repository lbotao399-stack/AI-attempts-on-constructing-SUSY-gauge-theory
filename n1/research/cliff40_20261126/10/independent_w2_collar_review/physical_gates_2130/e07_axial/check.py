from fractions import Fraction as F
from itertools import product
from math import factorial
import json
N=6; files=[]
for i in range(3):
    later=list(product(range(N),repeat=3-i))
    q=set(later);seen={later[0]};queue=[later[0]];tree=[]
    for x in queue:
        for j in range(len(x)):
            y=list(x);y[j]=(y[j]+1)%N;y=tuple(y)
            if y not in seen:tree.append((x,j));seen.add(y);queue.append(y)
    assert seen==q and len(tree)==len(q)-1
    unwrapped={(i,j,(0,)*i+(t,)+x) for t in range(5) for x in later for j in range(i+1,4)}
    wrapped={(i,i+1+j,(0,)*i+(5,)+x) for x,j in tree}
    assert not unwrapped&wrapped
    files.append((len(unwrapped),len(wrapped)))
assert files==[(3240,215),(360,35),(30,5)]
c=sum(sum(x) for x in files);assert c==3885
lo=F(33535,10**6);hi=F(33535624,10**9)
k=64
z=F(4);s=z
for j in range(1,k+1):z*=F(16,j*(j+1));s+=z
r=F(16,(k+1)*(k+2))
e8=sum(F(8)**j/factorial(j) for j in range(k+1))
assert (s+z*r/(1-r))/(4*e8)<hi
assert 20**3888*hi**3885<F(1,10**670)
assert F(5,4)**3888/lo**3<10**382
# e^2.3<10 and 5184/2.3>2253 suffice to cap the sourced lower certificate.
z=F(23,10);K=32;s=sum(z**j/factorial(j) for j in range(K+1));r=z/(K+1)
assert s+z**K/factorial(K)*r/(1-r)<10
assert F(5184)>2253*z
assert 3*(2253+31)>6800
assert F(1,10**158)*216*486*10**382>10**220
print(json.dumps(dict(status='PASS',retained_plaquettes_by_axis=files,native_abs_partition_upper='1e-670',
    same_coherent_thermal_upper='1e382',current_certified_source_L_bound_magnitude_below='1e-6800',
    source_L_required_with_this_Z_upper_above='1e110',actual_BB1_lower_certified=False),indent=2))
