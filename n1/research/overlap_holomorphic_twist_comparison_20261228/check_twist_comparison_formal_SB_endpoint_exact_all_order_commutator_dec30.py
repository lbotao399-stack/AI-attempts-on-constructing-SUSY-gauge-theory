"""Exact formal SB anchored exchange after primary Hom edge/color truncation.
The finite graph-order exclusion is analytic in the companion note.
"""
from pathlib import Path
from hashlib import sha256
import sys
base=Path(__file__).parent
p=Path(sys.argv[1]) if len(sys.argv)>1 else base/'check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py'
h=Path(sys.argv[2]) if len(sys.argv)>2 else base/'check_twist_comparison_N10_formal_Massey_first_homotopy_reduction_dec29.py'
assert sha256(p.read_bytes()).hexdigest()=='5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8'
assert sha256(h.read_bytes()).hexdigest()=='a699bbad01c420fcb09ead1e21937cab2f3b4f0b7c85f7954040d814598a39eb'
hsrc=h.read_text()
src=p.read_text();exec(src[:src.index('Y0=mul(B,S)')])
exec(hsrc[hsrc.index('def hnorm'):hsrc.index('def hassoc')])
assert hnorm(S,B)==sc(L,-F(1,3))
assert hnorm(S,C)==sc(r,F(1,12))
assert qfast(L)==sc(r,-F(1,3))
assert qfast(B)==sc(C,-2)
assert qfast(S)=={}
assert delta(hnorm(S,B))==sc(K,F(2,3))
assert add(qfast(hnorm(S,B)),hnorm(S,qfast(B)))==sc(r,-F(1,18))
print('PASS formal exact endpoint comm(S,B) = (2/3)t K - (1/18)t^2 R after edge/color truncation')
print('Scope: literal formal primary polynomial, not actual physical absolute commutator')
