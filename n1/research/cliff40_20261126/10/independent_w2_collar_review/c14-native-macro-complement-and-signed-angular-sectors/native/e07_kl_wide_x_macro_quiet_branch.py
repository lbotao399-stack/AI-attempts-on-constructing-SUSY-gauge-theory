import json
from pathlib import Path
from mpmath import iv
iv.dps=40
z=json.loads(Path('e07_kl_wide_x_directed_fourier.json').read_text())['values']
read=lambda d:iv.make_mpf(tuple(map(tuple,d)))
T=[tuple(map(read,v))for v in z]
X=[(4,3,2,2),(4,3,2,3),(0,0,0,1),(1,0,0,1)]
def norm(a,b):
 n=0
 for x,y in zip(a,b):n=n*6+(y-x)%6
 g=T[n]
 return abs(g[0])+sum(abs(x) for x in g[1:])
R=[sum(norm(a,b)for b in X)for a in X]
S=max(x.b for x in R)
print('restricted free AP four site row sums',R)
assert S<iv.mpf('.31')
# ||Gfull||<2+4*2/(1-2*.4)=42, remainder .004002 still good
assert (2+8/(1-2*iv.mpf('.31')))*iv.mpf('.004002')<1
