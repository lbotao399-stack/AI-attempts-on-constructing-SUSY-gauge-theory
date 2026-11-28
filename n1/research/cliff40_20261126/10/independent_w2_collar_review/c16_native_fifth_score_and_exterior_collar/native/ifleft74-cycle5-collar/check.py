from pathlib import Path
from fractions import Fraction as Q
import contextlib,io,json,hashlib
with contextlib.redirect_stdout(io.StringIO()):
 exec(Path('ifleft74-cycle5/rank.py').read_text())
from fractions import Fraction as Q
H=L-(NEW-P)
F={f for f in Y if C[f]&NEW}
D={e for e in pure if set(e)&NEW}
assert (len(H),len(F),len(D))==(56,78,70)
assert not any(H&set(e) for e in D)
assert not any(co(f,q)[1] for f in Y for q in nb(f) if q in H)
r=[(f,q,sorted(C[f]&NEW-P))for f in sorted(F) for q in sorted(set(nb(f))&H)]
assert len(r)==14==len({q for f,q,S in r})==len({f for f,q,S in r})
assert all(co(f,q)==(1,0) and not any(co(f,x)[1]for x in nb(f)) for f,q,S in r)
effective=[(f,q,S)for f,q,S in r if S]
assert len(effective)==6 and sum(len(S)for f,q,S in effective)==7
assert all(len(nb(f))==8 for f,q,S in effective)
def penalty(radius):
 a=Q(7,4)*radius
 e=a/(1-a)
 L=e/(1-e);g=36*radius
 E=Q(382);A=Q(1);Ak=Q(5);U=Q(5);Uk=Q(257,8)
 C=Q(1154700539,10**9)*L+L*L
 assert Q(1154700539,10**9)**2>Q(4,3)
 return Uk*L+U*E*C+U*g+2*A*L*(Ak+A*E)+2*A*(Ak*L+A*E*C+A*g)
parent=Path('ifleft74-cycle5-score/receipt.txt')
assert hashlib.sha256(parent.read_bytes()).hexdigest()=='751a46ed854c37b12576aec2b9f453c59f87bd738c446309b130ac04e1f261be'
Z=Q(parent.read_text().split('wide physical upper ')[1].splitlines()[0])
def up(x,n=12):return str(Q(-(-x.numerator*10**n//x.denominator),10**n))
rows={}
for j in [25000,30000,35000,40000]:
 t=Q(1,j);v=penalty(t)
 assert Z+v<0
 rows[str(t)]=dict(outward_penalty=up(v),outward_mixed_upper=up(Z+v),strict_Haar_mass_lower=str((t**3/6)**6))
print(json.dumps(dict(boundary_contacts=r,constrained_H=sorted(q for f,q,S in effective),free_H=sorted(H-{q for f,q,S in effective}),available_shape=[56,14,6,7], collars=rows,sha256={str(p.relative_to(Path.cwd()) if p.is_absolute() else p):hashlib.sha256(p.read_bytes()).hexdigest() for p in [Path(__file__),parent,Path('ifleft74-cycle5/rank.py'),Path('ifleft74-cycle5/geometry.json')]}),indent=2))
