import contextlib,io
from pathlib import Path
p=Path('ifa34-b130-harmonic/transfer.py');H={}
with contextlib.redirect_stdout(io.StringIO()):exec(p.read_text()[:p.read_text().index('H0=')],H)
s=p.read_text()
with contextlib.redirect_stdout(io.StringIO()):exec(s[s.index('@lru_cache(None)\ndef mu'):s.index('for child,parent')],H)
P=Path('ifa34-b130-full-zvw/transfer.py');T={'__file__':str(P)}
with contextlib.redirect_stdout(io.StringIO()):exec(P.read_text()[:P.read_text().index('J=poly([0,3]')],T)
Q=H['Q'];f=H['f'];poly,du,move=map(H.get,['poly','du','move']);co=H['coef']
raw=H['json'].loads(Path('ifa34-b130-harmonic/receipt.json').read_text())
W=T['W']
# Keep all source channels; v unary loses both old w/a shared unaries.
V=poly([0,3],40,lambda n:Q(1,f(n)),1)
for i in range(2):V=du(V,poly([50,14],24,co,2))
V=du(V,W)
Vs=[du(V,[[Q(a)for a in L]for L in pair]) for pair in raw['coefficients']]
R=[move(A,6,l)for A,l in zip(Vs,[0,1,0,2])]
# Every coefficient rounding error is <2^-128, uniform on |u|<=1.
den=2**128
R=[[[Q((a*den)//1,den)for a in L]for L in A]for A in R]
assert len(R)==4
print(H['json'].dumps(dict(coefficients=[[[str(a)for a in L]for L in A]for A in R],round_uniform=str(Q(sum(len(L)for A in R for L in A),den)),left_tripath=True,mid_full_hair=T['v'],third_full_haar=T['w'],remaining_anchored=sorted((T['pins']|set(map(tuple,H['R']['physical_outer_points'])))-set(map(tuple,H['R']['chain'][1:])))),indent=2))
