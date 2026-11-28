from fractions import Fraction as Q
from math import factorial
from itertools import product
from pathlib import Path
from hashlib import sha256
import argparse,json
ap=argparse.ArgumentParser()
ap.add_argument('baseline',type=Path,help='Pinned e07_AP_native_C6_asymmetric_vacuum/receipt.json')
arg=ap.parse_args()
s=arg.baseline.read_bytes()
assert sha256(s).hexdigest()=='0ced652cb74935f061756da8150847dbe601a2bdefe0b2669fa57fff3c963ee6'
assert json.loads(s)['actual_native_log_C6_strict_lower_with_vacuum_mean']==149.48
L=6; XX=list(product(range(L),repeat=3))
def move(p,i):return tuple((a+(j==i))%L for j,a in enumerate(p))
links=[(x,move(x,j)) for x in XX for j in range(3)]
tree={(x,y) for x,y in links if (y[0]-x[0])%L==1 and x[0]<5 or ((y[1]-x[1])%L==1 and x[0]==0 and x[1]<5) or ((y[2]-x[2])%L==1 and x[:2]==(0,0) and x[2]<5)}
match={((x,y,z),(x+1,y,z)) for x,y,z in XX if x in (0,2,4)}
assert len(links)==648 and len(tree)==215 and match<=tree and len(match)==108 and len({x for xy in match for x in xy})==216
time_match={(0,1),(2,3),(4,5)}
assert len(set().union(*map(set,time_match)))==6
ns=(len(links)-len(tree))*len(time_match); ng=len(match)*6
def It(n,k):return Q(22**(2*k+n),factorial(k)*factorial(n+k))
def Ib(n,k=100):
 res=sum(It(n,j) for j in range(k+1))
 return res,res+It(n,k+1)/(1-Q(22**2,(k+2)*(n+k+2)))
def rat(n):
 a,b=Ib(n);c,d=Ib(1);return a/d,b/c
m0,m1=rat(2);u0,u1=rat(3)
r2=3*m0/44; r4=15*u1/44**2
def gain(lo,hi):return lo**2*r2**2/6-hi**4*r4**2/72
ls=8*m0*m0;hs=8*m1*m1
ga=ng*gain(Q(8),Q(8));sp=ns*gain(ls,hs)
bound=Q(14948,100)+ga+sp
assert sp>Q(4957,100) and ga>Q(2814,100)
assert bound>Q(22719,100)
assert Q(14948,100)+sp>Q(19905,100)
print(json.dumps(dict(physical_spatial_time_pairs=ns,physical_temporal_Gauss_pairs=ng,spatial_pair_total_gain_lower=float(sp),Gauss_pair_total_gain_lower=float(ga),same_measure_scalar_and_true_Z_log_lower=float(bound),strict_combined_floor=227.19, spatial_pairs_only_floor=199.05)))
