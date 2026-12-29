"""Endpoint universal geometric primitive equals literal normalized primary hnorm.
Exact checks supplement analytic binomial proof; no absolute product.
"""
from pathlib import Path
from hashlib import sha256
import sys
base=Path(__file__).parent
p=Path(sys.argv[1]) if len(sys.argv)>1 else base/'check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py'
h=Path(sys.argv[2]) if len(sys.argv)>2 else base/'check_twist_comparison_N10_formal_Massey_first_homotopy_reduction_dec29.py'
u=Path(sys.argv[3]) if len(sys.argv)>3 else base/'check_twist_comparison_universal_free_center_primitive_dec30.py'
assert sha256(p.read_bytes()).hexdigest()=='5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8'
assert sha256(h.read_bytes()).hexdigest()=='a699bbad01c420fcb09ead1e21937cab2f3b4f0b7c85f7954040d814598a39eb'
assert sha256(u.read_bytes()).hexdigest()=='e76a5dadbe79388573fbfacb9f5f24b8e63edb6e82b0b934b54e8b6db212a2a7'
universal_src=u.read_text()
src=p.read_text();exec(src[:src.index('Y0=mul(B,S)')])
s=h.read_text();exec(s[s.index('def hnorm'):s.index('def hassoc')])
s=universal_src;exec(s[s.index('def comps'):s.index('for th in [')])
for A,D in [(S,B),(S,C),(B,S),(C,S),(B,C),(C,B),(C,C),(L,S),(PC,PB),(PC,C),(S,L)]:
 assert hnorm(A,D)==jp(A,D,F(1),F(0))
print('PASS universal endpoint θ=1→0 equals primary normalized hnorm on mixed, odd-odd and high derivative roster')
print('Scope: homotopy coefficient universal algebraic identity, not absolute product or all-loop physical comparison')