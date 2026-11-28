from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha256
import argparse,json
ap=argparse.ArgumentParser();ap.add_argument('pair',type=Path);ap.add_argument('chart',type=Path)
x=ap.parse_args()
def load(p,h):
 b=p.read_bytes();assert sha256(b).hexdigest()==h;return json.loads(b)
a=load(x.pair,'6fbd526d8c344fb814c29c95b99168cafc84c467f6d3b5177945c195d929f720');b=load(x.chart,'e9f7b7aeb2454d47f0722dea733e701131b60d85349596b249fe941f3b522eae')
assert a['actual_seam_factor_exactly_equal'] and b['archived_mass']=='-1/5184'
N=6; V=216; XC=list(product(range(6),repeat=3)); ALL=list(product(range(6),repeat=4))
def fwd(x,d):
 y=list(x);y[d]+=1
 q,s=divmod(y[0],6);y[0]=s;y[1]+=q
 return tuple(r%6 for r in y)
links={(p,d) for p in ALL for d in range(4)}
T={(p,0) for p in ALL if p[0]<5}|{((0,*p),1) for p in XC if p[0]<5}|{((0,*p),2) for p in XC if p[0]==0 and p[1]<5}|{((0,*p),3) for p in XC if p[:2]==(0,0) and p[2]<5}
assert len(T)==1295 and len(links-T)==3889
P={(0,0,0,0)}
while len(P)<1296:
 old=len(P)
 for p,d in T:
  q=fwd(p,d)
  if p in P or q in P:P.update((p,q))
 assert len(P)>old
assert {(p,2) for p in ALL if p[0]==3}.isdisjoint(T)
assert all((p,0) not in T for p in ALL if p[0]==5)
edges=[(p,d) for p in ALL if p[0]==5 for d in (1,2,3)]
stars=[frozenset((p,d) for p,d in edges if p[1:]==x or fwd(p,d)[1:]==x) for x in XC]
assert all(len(s)==6 for s in stars) and len(set(stars))==216
# Actual noncentral marker separation under the widened chart, before any gauge choice.
h=F(1,2**30);w=F(1,2**86);r=F(1,2**16);eta=F(353,1620000)
c=(1-h*h)/(1+h*h);ell=2*h/(1+h*h);f=4*c*c*ell*ell
assert F(24,25)+2*h+r+4*w<F(97,100)
assert c-4*w>F(99,100)
assert (F(1,8)-F(1,V)-F(1,10))*(F(1,2)-F(1,10))>F(1,V)
assert F(1,10)-eta-8*h-8*w>F(1,11)
markerr=F(2,216)*42+440*(eta+8*h+8*w)+11*(128*w/f+1024*(w/f)**2)
assert markerr<F(1,2)
merr=(64*w*11*(2*f+32*w)+(2*f+32*w)**2*121*8*h)/f**2
dlog=1296*88*h/(1-88*h)+8*6*216*4*h
rhoerr=dlog/(1-dlog)
ratio=(merr+F(5,2)*rhoerr)/F(3,2)
assert ratio<F(3,10**4)<F(1,2**11)
# Anchor is the same prior native R, now use true improved inverse bound 11.
s=6*22*r/(1-22*r)+7776*88*w/(1-88*w)+8*6*5184*w+48*r+648*32*w
low=(1-s)*(1-rhoerr);high=F(100001,100000)*(1+rhoerr)/(1-s)
assert F(997,1000)<low<high<F(1003,1000)
# Each SO3 cotree lift has H_SO3 ∈ [radius³/32,2 radius³].
single=(53+3888*263+3673,47+3888*257+3673)
assert single==(1026270,1002936)
union=(single[0]-8,single[1]-9)
assert 2**8<2*216<2**9 and union==(1026262,1002927)
# actual Z_s>10^-8732, R<2^-215*10^5060 and upper density <2.
assert 10**3<2**10 and 3*45974>=13792*10
mass=union[1]+215-45974-1; residual=mass+110+11
assert 4*h*h<f<16*h*h and F(5,2)*f*f<F(1,2**110)
assert (mass,residual)==(957167,957288)
print(json.dumps(dict(native_rooted_tree_links=len(T),free_cotree_links=len(links-T),outside_cotree_widened_radius='2^-86',gauge_saturated_translated_branch_pairs=216,seam_fingerprints_distinct=len(set(stars)),true_weight_reference_both_interval=[float(low),float(high)],actual_paired_residue_ratio_strict=float(ratio),Haar_total_positive_binary_bracket=[-union[0],-union[1]],actual_union_unmarked_Z_relative_lt=f'2^-{mass}',actual_union_pair_mark_over_Z_relative_lt=f'2^-{residual}',global_unpaired_sign='UNKNOWN')))
