from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import contextlib,io,json
C0=Path('ifleft74-cycle5-collar/check.py')
with contextlib.redirect_stdout(io.StringIO()):
 exec(C0.read_text().split('rows={}')[0])
S6={q for f,q,d in effective}
r6=[(f,q)for f in Y for q in nb(f)if q in S6]
p6=[e for e in pure if set(e)&S6]
assert len(r6)==25==len({f for f,q in r6}) and len(p6)==sum(len(set(e)&S6)for e in p6)==23
assert all(not co(f,q)[1]for f,q in r6) and all(not co(*e)[1]for e in p6)
outside_evens={f for f in Y if set(nb(f))&H and not(C[f]&NEW-P)}
outside_bonds={e for e in pure if set(e)&H}
assert (len(outside_evens),len(outside_bonds))==(196,180)
assert all(not co(f,q)[1]for f in outside_evens for q in nb(f))
assert all(not co(*e)[1]for e in outside_bonds)
def bounds(r, allH):
 a=Q(7,4)*r
 e=a/(1-a);L=e/(1-e)
 c=Q(1154700539,10**9)*L+L*L;d=36*r
 dA=L
 dC=7*L
 dD=5*L+382*c+d
 dB=382*L+d+((4*196+180+18*r) if allH else 98*r)
 glue=dC*dB+2*dA*dD+2*dA*dA*dB
 bound=Z+penalty(r)+glue
 return dict(a_deviation=up(dA),c_deviation=up(dC),d_deviation=up(dD),b_deviation=up(dB),pointwise_true_upper=up(Z+penalty(r)),cross_term_absolute=up(glue),integrated_true_upper=up(bound),negative=bound<0)
out={'six_cap_rest_fixed':{str(r):bounds(r,False) for r in [Q(1,25000),Q(1,30000)]},'all_56_original_correlated':{str(r):bounds(r,True) for r in [Q(1,25000),Q(1,50000),Q(1,60000),Q(1,80000),Q(1,100000)]}}
assert out['six_cap_rest_fixed']['1/25000']['negative']
assert out['all_56_original_correlated']['1/80000']['negative']
out['source']={str(p.relative_to(Path.cwd()) if p.is_absolute() else p):sha256(p.read_bytes()).hexdigest() for p in [Path(__file__),C0,Path('ifleft74-cycle5-score/receipt.txt'),Path('if90-fullglue/check.py'),Path('native48_orbit_shell_sixth_halves.json')]}
print(json.dumps(out,indent=2))
