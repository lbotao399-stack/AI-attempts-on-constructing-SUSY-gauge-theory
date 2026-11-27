from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import re
for fn,h in [('e07_nine_shared_1.txt','cbbdb247a86ba4b6f7c6afc916ce87f7b2ba8c56dd7b5eae2798140d31086a6a'),('e07_nine_shared_2.txt','740d1bbc7907db67d4f0ed03b4b4239f6d7bca5d4015fda87cfbbf7b4575d336')]:
 assert sha256(Path(fn).read_bytes()).hexdigest()==h
get=lambda s,l:next(x for x in s.splitlines() if x.startswith(l))
dc=[F('0.0023259083303810717'),F('0.0023259116334591688')]
dr=[F('0.0000035218155267'),F('0.0000035095941741')]
nr=[tuple(map(F,['1.032190203620183102407268564e-14','5.555215785236343897592731436e-14'])),tuple(map(F,['-1.354933864998252671253058410e-13','-3.346424047324461287469415895e-14']))]
def prod(a,b):return (min(x*y for x in a for y in b),max(x*y for x in a for y in b))
# Robust broad bridge uses original degree-four positive 36 rule for two even Pf carrier gates.
def even(x,r):
 k=(F('1.50')*F(x))**2; L=r*k/(4*(1-k)); return 1-L,1/(1-L)
for j in range(2):
 k=j+1; s=Path(f'e07_nine_shared_{k}.txt').read_text()
 zs=get(s,'new true W,J, pair moment and composition').split(']')[-1].split()
 T,W=map(F,zs[5:7]); Z=(T-W,T+W)
 D=(dc[j]-dr[j],dc[j]+dr[j])
 # Fuzzy isolated base weights are many times more conservative than logged directed residual.
 stage=Path('e07_sixth_alt_stage.txt' if k==1 else 'e07_sixth_stage_moment.txt').read_text()
 M=F(get(stage,'true isolated masses pair single triple product delta').split()[-2])
 V=F(get(s,'actual same-law fourth-remote W/Pf singleton mass, plus full-four composition').split()[-8])
 U=F(zs[0]); pad=F('2e-6')
 broad=prod(prod(prod((M-pad,M+pad),(V-pad,V+pad)),(U-pad,U+pad)),prod(even('.00810',16),even('.0243',32)))
 absD=prod(Z,D); broadD=prod(broad,D); absN=prod(Z,nr[j])
 assert F('.0022')<broadD[0]<=absD[0]<absD[1]<=broadD[1]<F('.0023')
 # Same bridge on original raw numerator, while ratio is independent of Z.
 print(f't{k}: true isolated remote mass',list(map(float,Z)),'independent broader',list(map(float,broad)))
 print('same native D_rel',list(map(float,D)),'raw D relative to frozen base Pf and eight bare h48',list(map(float,absD)),'broad raw D',list(map(float,broadD)),'raw N',list(map(float,absN)))
print('Verified original patch Dmin=.0022, Dmax=.0023 after positive remote scale on both numerator and denominator; no use of .0023259 as raw D')
