"""Exact regular formal fixed BS projection test, no physical coefficient."""
from pathlib import Path
from hashlib import sha256
p=Path(__file__).with_name('check_twist_comparison_N8_X_receiver_orthogonal_gauge_dec29.py')
assert sha256(p.read_bytes()).hexdigest()=='6741e7064712665b4c6279a426ccc0e4660fd6982434f312d3be8d44947989d2'
import runpy
globals().update(runpy.run_path(str(p)))
# Fixed classical outgoing complement in N6, degree r2.
E6=[P,invbasis(0,2,6)[0],PA]
dE6=[delta(e) for e in E6]
assert rank(dE6)==3
Yp1=dpre(E6,sc(qfast(Y0),-1))
diff=add(Yp1,sc(Y1,-1))
assert not delta(diff)
inc=sum([invbasis(h,1,6-2*h) for h in range(4)],[])
R1=dpre(inc,diff)
assert delta(R1)==diff
assert not cartan(mul(mul(S,S),R1))
assert not cartan(mul(Z,delta(R1)))
print('PASS fixed BS projection first-order difference exact and both chi targets invariant: R1 terms', len(R1))
