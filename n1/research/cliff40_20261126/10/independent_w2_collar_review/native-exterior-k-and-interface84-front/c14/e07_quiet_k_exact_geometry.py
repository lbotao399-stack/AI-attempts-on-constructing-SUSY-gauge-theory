from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json
ns={}
exec(Path('e07_nine_outer_open_patch.py').read_text().split('# Scalar exact outward estimates.')[0],ns)
k=((0,2,3,2),3)
assert k not in ns['ld'] and k not in ns['marked'] and k not in ns['A']
assert all(k not in ns['word'](x,ns['plane'](a,b))for x,a,b in ns['inc'])
assert k in [(tuple(z),j)for z,j in json.loads(Path('e07_outer_anisotropic_ports.json').read_text())['quiet_rooted_residual']]
words=[ns['word'](x,ns['plane'](a,b))for x in ns['L']for a,b in ns['dirs']if k in ns['word'](x,ns['plane'](a,b))]
assert len(words)==6 and all(len(x)==len(set(x))==4 for x in words)
def q(k,t):
 return ((1-t*t)/(1+t*t),*(2*t/(1+t*t)if j==k else F(0)for j in (1,2,3)))
I=q(3,F(0))
def mul(x,y):
 return(x[0]*y[0]-sum(x[i]*y[i]for i in (1,2,3)),*(x[0]*y[i]+x[i]*y[0]+x[1+i%3]*y[1+(i+1)%3]-x[1+(i+1)%3]*y[1+i%3]for i in (1,2,3)))
def cj(x):return x[0],-x[1],-x[2],-x[3]
def val(z,case):
 x,k0=z
 if k0 in (0,3):return I
 return q(k0,F(-1 if k0==1 and (x[0]==case or x==(5,0,0,0))else 1,200))
for i in range(6):
 for a in range(4):
  v=tuple(F(j==a)for j in range(4))
  for word in words:
   p=I
   for j,L in enumerate(word):
    x=v if L==k else val(L,i)
    p=mul(p,x if j<2 else cj(x))
   assert p[0]==v[0]
print('exact Fraction quiet k readset 0 active/mark/direct, six original inactive plaquettes equal k0 on entire physical SU2 on all six actual sheets; rooted residual')
