from pathlib import Path
from hashlib import sha256
pins={'nine_final.py':'65a10cf0465345278b6ce975a66a01d06ae1aafeeb1497f3e7a21b77c7f977d9',
'strict-nine.log':'4f5f0b6ada057ba760a80b8ec3b33c19aeba2a0526ea1b9e3b390c563d7dc667',
'source-basis-pinned.md':'91955c0f45a285fd9028a7126268c3e4b090417d1a2f1e01d748ae083f23beff',
'gap-chart-pinned.md':'bd5a041fc018cc299403a2bc68f606212d7538d4d413276ed6b1e39b204d1724',
'measured-pinned.md':'4bbff4c80759606d2dd91279e2e8abdee264cc74f73123cb7efca7e0e0fb6215'}
for p,h in pins.items():assert sha256(Path(p).read_bytes()).hexdigest()==h
exec(compile(Path('nine_final.py').read_text(),'<original exact full nine>', 'exec'))
def halo(u,b):
 # Pointwise conditional multiplicative density equivalence at z=0.
 Bnew=1/(1-2*b)
 cr=F('.0037'); j=4*cr*cr/((1-2*A)*(1-2*F('.074')))
 lb=6*j/(1-j); BBw=1/(1-2*lb)
 Tot=Z*BBw*Bnew
 err=(cur*Bnew+u)*BBw
 def tr(x,t):
  return max(F(0),sqrt_bounds(x[0])[0]-t)**2/Tot,(sqrt_bounds(x[1])[1]+t)**2*Tot
 p=tr(P,F(1415,1000)*err); v=tr(V,err); n=tr((Q[0]-N0**2,Q[1]),err)
 return (1-odd*odd)*p[0]+v[0]-n[1],p[1]+v[1]-n[0]
assert halo(F(0),F(0))==sign(cur)
for r in map(F,('1e-9','2e-9','2.5e-9','3e-9','4e-9','5e-9')):
 print('all exterior total fundamental radians',float(r),'enclosure',*[float(x) for x in halo(F('5.60')*r,F(400)*r)])
assert F('.463')**2>4*F(13,3)/81
assert 2*F('1.002')*F('1.456')*F('.463')+2*F('1.456')**2<F('5.60')
assert 48+(8*2+24*2*F('.463'))/(2*F('.47'))<90<400
assert F('.003')-F(2,1300)>F('.001')  # all active reference intra-cell cap margin
r=F('2e-9')
lo,hi=halo(F('5.60')*r,400*r)
assert F('-3.323e-6')<lo<hi<F('-5e-11')
d=3904-9
# Strict open product box inside l1 halo: width r/d in every genuine coordinate.
# Simple exact cap bound (2/pi)*.99²/3>.2. Reference caps normalized
# on [0,.003]; dividing each cap by its larger prior cap only raises its mass.
assert F(7,11)*F('.99')**2/3>F('.2')
M=(F('.2')*(r/d)**3)**d
# Native oriented positive lifted Pf lower and upper from singular values,
# Wilson beta8 action 0..124416; measured likelihood uses event even in roots.
assert F('.47')/9>F(1,20) and 1/Z>F('.98')
prob=F('.98')*M/F(20**7776*3**124416)
# outward logarithmic exponent via exact integer comparison, no huge output.
a,b=0,300000
while b-a>1:
 c=(a+b)//2
 if prob>F(1,10**c): b=c
 else:a=c
print('native measured collar > 10^(-%d), positive true joint all-nine plus 3895 exterior' %b)
