from fractions import Fraction as F
from itertools import product
from math import factorial
from hashlib import sha256
from pathlib import Path
import sys,json
hashes=['fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e','888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d']
assert len(sys.argv)==3
for p,s in zip(sys.argv[1:],hashes):assert sha256(Path(p).read_bytes()).hexdigest()==s
N=6
def step(x,a,k):
 y=list(x);y[a]=(y[a]+k)%N;return tuple(y)
def edge_word(x,word):
 edges=[]
 for a,k in word:
  y=step(x,a,k);edges.append((x if k>0 else y,a));x=y
 return edges
links=(((0,1,0,0),2),((1,1,0,0),2))
planes=[(a,b) for a in range(4) for b in range(a+1,4)]
touch=[set(),set()]
for x in product(range(6),repeat=4):
 for a,b in planes:
  p=set(edge_word(x,[(a,1),(b,1),(a,-1),(b,-1)]))
  for i,e in enumerate(links):
   if e in p:touch[i].add((x,a,b))
assert list(map(len,touch))==[6,6] and len(touch[0]&touch[1])==1
w=[(1,1),(2,1),(1,-1),(2,-1)]
for t,u in enumerate(links):
 assert [edge_word((t,0,0,0),w[j:]+w[:j]).count(u) for j in range(4)]==[1,0,0,0]
D=sum(i*i for i in range(1,14));assert D==819
De=sum((n+1)**2 for n in range(0,13,2));Du=sum(i*i for i in range(1,15))
assert (De,Du)==(455,1015)
b=F(1,8*D)
assert (b*b/F(2*10**42))**2>F(1,10**100)
x=F(23,10)
assert sum(x**j/factorial(j) for j in range(41))+x**41/factorial(41)/(1-x/42)<10
assert 42*x>96 and 77*x>176
k=1024
err=F(176)**(k+1)/factorial(k+1)
assert err<F(1,10**300)
assert err*10**77<F(1,10**223)
print(json.dumps(dict(status='PASS',native_selected_endpoints=['t0','t1'],private_plaquettes=[5,5],shared_temporal_plaquettes=1,unmarked_even_harmonic_basis_each=De,marked_full_harmonic_basis_each=Du,cofactor_bidegree_cap=[13,13],same_native_both_end_squared_flux_moment_strict_lower='1e-100',degree1024_local_weight_uniform_absolute_tail='1e-300',local_positive_partition_relative_tail='1e-223',actual_adjacent_BB_margin_proven=False),indent=2))
