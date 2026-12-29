"""Exact Cartan split of the pinned N10 formal marked Massey benchmark.
The alternate first-homotopy route itself replays the full original primary checker."""
from pathlib import Path
from hashlib import sha256
import runpy
base=Path(__file__).with_name('check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py')
alt=Path(__file__).with_name('check_twist_comparison_N10_formal_Massey_first_homotopy_reduction_dec29.py')
assert sha256(base.read_bytes()).hexdigest()=='5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8'
assert sha256(alt.read_bytes()).hexdigest()=='a699bbad01c420fcb09ead1e21937cab2f3b4f0b7c85f7954040d814598a39eb'
ns=runpy.run_path(str(alt))
globals().update(ns)
axis=cartan(Xaxis); key=next(iter(axis))
def ratio_exact(v):
    r=cartan(v).get(key,0)/axis[key]
    assert cartan(v)==sc(axis,r)
    return r
# Primary orientation W=S⋆U−Z⋆Y−H. Full H=−(2h1+h2).
# Alternate checker overwrites adjust-related helper names, but preserves primary_U1new.
parts={
    'S U1 unadjusted':mul(S,U1),
    'S delta-closed adjustment':mul(S,add(primary_U1new,sc(U1,-1))),
    'minus ZY1':sc(mul(Z,Y1),-1),
    'm1(S,U0)':m1pure(S,U0),
    'minus m1(Z,Y0)':sc(m1pure(Z,Y0),-1),
    'minus H from 2h1':sc(h1,2),
    'minus H from h2':h2,
}
ratios={k:ratio_exact(v) for k,v in parts.items()}
assert list(ratios.values())==[F(-7,2),F(13,4),F(0),F(0),F(0),F(4),F(0)]
assert sum(ratios.values())==F(15,4)
assert ratio_exact(mul(S,primary_U1new))==F(-1,4)
assert ratio_exact(mul(S,U1h))==F(-1,4)
assert ratio_exact(mul(S,m1pure(Z,B)))==0
assert ratio_exact(mul(S,hassoc(B)))==0
assert ratio_exact(sc(mul(S,Vprim0),2))==F(-1,4)
# In the alternate V1 residual the two direct first marked products have zero Cartan.
assert not cartan(m1pure(S,K0))
assert not cartan(m1pure(Z,C))
assert cartan(V1)==cartan(add(mul(S,K1),sc(hassoc(C),-1)))
assert cartan(qfast(Vprim0))==cartan(V1)
for k,r in ratios.items():print(k, r)
print('corrected S U1',F(-1,4),'marked H contribution',F(4))
print('alternate U1 axis comes entirely from 2 S Vprim0; V1 axis only S K1-HSSC')
print('PASS exact split 15/4=4-1/4; formal only, not actual corrected U or NP prefactor')
