from decimal import Decimal as D,getcontext
from pathlib import Path
from math import factorial as f
import sys
getcontext().prec=96
n=int(sys.argv[1])
assert 10<=n<=16
def atan(z):
 return sum((-1)**j*z**(2*j+1)/D(2*j+1) for j in range(150))
pi=16*atan(D(1)/5)-4*atan(D(1)/239)
def cs(z):return sum((-1)**j*z**(2*j)/D(f(2*j)) for j in range(99))
pad=D('1e-70')
root=Path('if90-join')
fs=[]
for j in range(1,n+1):
 q=cs(pi*j/(n+1)); g=50+14*q
 e=(3*q).exp(); E=[sum((g/4)**i*D((2*i)**a)/D(f(i)*f(i+1)) for i in range(75)) for a in (0,1)]
 w=2*(1-q*q)/(n+1)
 z=e*w*E[0]; dz=e*w*(3*q*E[0]+E[1])
 name=f'n{n}-{j:02}'
 (root/(name+'.node')).write_text(f'{q-pad} {q+pad}\n')
 fs.append(f'{name} {z-pad} {z+pad} {dz-pad} {dz+pad}')
(root/f'n{n}.weights').write_text('\n'.join(fs)+'\n')
