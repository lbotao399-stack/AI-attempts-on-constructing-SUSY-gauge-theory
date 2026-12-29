"""Exact finite rational verification of formal SC endpoint and SB Ward corollary.
All-order truncations are analytic edge counts in companion source note.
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
assert hnorm(S,C)==sc(r,F(1,12))
assert not delta(S) and not delta(C) and not qfast(S) and not qfast(C)
assert not delta(K) and qfast(K)==sc(delta(r),-F(1,6))
assert not qfast(r)
assert add(sc(qfast(K),F(2,3)),sc(delta(r),-F(1,18)))==sc(delta(r),-F(1,6))
print('PASS formal exact endpoint SC and SB Ward coefficient')
print('Scope: formal only, no higher physical commutator')
