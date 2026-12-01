"""Check same-threshold physical-root sharpening and prior outward log."""
from fractions import Fraction as Q
from pathlib import Path
import hashlib,re
N=42; V=N**4; n=6*V; D=9*V-3
assert n//9==2074464 and n%9==0
assert Q(3,4)**9<Q(1,10)
assert n>=225
assert Q(3,2*10**6)*Q(1,10**25)<Q(1,2*10**30)
assert 2*10**70*N**8>310 and 24*N**8>1 and D>0
delta=Q(204,99999)
b=(213*delta+2*delta**2)/290000
assert b==Q(24140221,16110788890500)<Q(3,2*10**6)
# Verify elementary p-scaling monotonicity on an exact grid;
# all p in [0,1] also follow from denominator ≥99999 and p²≤p.
for k in range(1,128):
    p=Q(k,128)
    ds=204*p/(10**5-p)
    assert ds<=delta*p and (213*ds+2*ds**2)/290000<=p*b
f=Path(__file__).with_name('ward_N42_bare_limit_interval.log')
data=f.read_bytes()
assert hashlib.sha256(data).hexdigest()=="a6bfc10a2498134da0a992aab54c9819785ffda6347b58342c362343c46d5b59"
match=re.search(r"outward mean-value refined root \[([^,]+), ([^\]]+)\]",data.decode())
assert match
vlo,vhi=map(Q,match.groups())
lo=Q(-265248771531793486119466621,10**30)
hi=Q(-265248771531793486119466619,10**30)
assert hi-lo==Q(2,10**30)
assert vlo-lo>Q(1,2*10**30) and hi-vhi>Q(1,2*10**30)
print("PASS: unchanged N42 g1, complex-to-real budget gain p=(3/4)^n, original actual root inside existing 2e-30 rational bracket")
