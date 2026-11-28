from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
axes=[(1,0,0),(0,1,0),(0,0,1)]
cube=[(1,a,b) for a,b in product((-1,1),repeat=2)]
L=[(x,1,F(2,15))for x in axes]+[(x,3,F(3,20))for x in cube]
def df(n):
 v=1
 while n>1:v*=n;n-=2
 return v
n=0
for i,j,k in product(range(5),repeat=3):
 d=i+j+k
 if d>4:continue
 n+=1
 if d%2:continue # genuine antipodal inversion cancels identically
 z=sum(w*F(v[0]**i*v[1]**j*v[2]**k,s**(d//2))for v,s,w in L)
 tgt=0 if any(x%2 for x in (i,j,k))else F(df(i-1)*df(j-1)*df(k-1),df(d+1))
 assert z==tgt
assert sum(w for _,__,w in L)==1
out=dict(scope='exact degree-four angular design for native r inversion; unrun sphere integral',degree=4,monomials=n,
 lines=[dict(vector=v,norm_square=s,weight=str(w))for v,s,w in L],existing_color1_color3=2,
 remaining_native_cases=30,proof='p even projection valid after angular orbit or complete rule, not one arbitrary line')
Path('e07_kl_wide_x_r_sphere_7line_check.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
