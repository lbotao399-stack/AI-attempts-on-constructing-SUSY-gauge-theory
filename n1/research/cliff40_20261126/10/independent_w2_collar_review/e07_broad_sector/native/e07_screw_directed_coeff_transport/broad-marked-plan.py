from fractions import Fraction as F
from collections import Counter
import itertools,json
E=[]
for u,v in [(0,0),(2,0),(4,0),(1,1),(3,1)]:
 for i,j,k,l,e,m in itertools.product(range(6),range(6),range(5),range(5),range(2),range(5)):
  q=i+j+e+m;s=k+l+e+m
  if q<=5 and s<=4 and q%2==1 and s%2==0 and (j+l+m+v)%2==0:
   E.append((i,j,k,l,e,m,u,v))
assert len(E)==710
C=Counter((e,v) for i,j,k,l,e,m,u,v in E)
zs=[F(0),F(3,5),F(1)];ds=[F(3,5),F(5,13)]
even_vandermonde=(zs[1]**2-zs[0]**2)*(zs[2]**2-zs[0]**2)*(zs[2]**2-zs[1]**2)
odd_det=ds[0]*F(4,5)*ds[1]*F(12,13)*(ds[1]**2-ds[0]**2)
assert even_vandermonde and odd_det
print(json.dumps(dict(status='EXACT_FULL_W_MARKED_TRANSFER_PLAN_NO_NODES_EVALUATED',feature_bound=len(E),counts_by_transverse_dot_and_w_sine_parity={str(z):n for z,n in C.items()},
 even_w_scalar_nodes=list(map(str,zs)),odd_w_scalar_nodes=list(map(str,ds)),even_angular_det=str(even_vandermonde),odd_angular_det=str(odd_det),
 worst_number_48_port_mark_factorizations_without_cache=710*4*36,actual_fully_paid_sector_proof='broad-character.json',feature_order=E)))
