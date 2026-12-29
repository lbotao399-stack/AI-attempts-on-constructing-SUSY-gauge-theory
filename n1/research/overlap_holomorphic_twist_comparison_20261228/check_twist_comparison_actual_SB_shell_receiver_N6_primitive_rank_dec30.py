"""Exact N6 primitive rank, independent moving shell receiver limits.
No actual operator rate or source verification claimed by this checker.
"""
from pathlib import Path
from hashlib import sha256
import sys
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py')
assert sha256(p.read_bytes()).hexdigest()=='5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8'
src=p.read_text();exec(src[:src.index('Y0=mul(B,S)')])
for r0,expected,rank in [(1,[0,1,1,0],[0,1,1,0]),(2,[1,3,2,0],[1,2,0,0])]:
 V=[invbasis(h,r0,6-2*h) for h in range(4)]
 assert [len(x) for x in V]==expected
 assert [len(rp([delta(w) for w in x])[0]) for x in V]==rank
 print('N6 r',r0,'dims',expected,'delta rank',rank)
P2=invbasis(2,1,2)[0]
Pexact=add(*(mono(e=(zero+(a,),x+(b,)),o=(y+(c,),),c=eps(a,b,c)) for a,b,c in product(colors,repeat=3)),*(mono(e=(zero+(a,),y+(b,)),o=(x+(c,),),c=-eps(a,b,c)) for a,b,c in product(colors,repeat=3)))
assert P2 in (Pexact,sc(Pexact,-1))
assert len(rp([K,delta(P2),r])[0])==3
assert delta(L)==sc(K,-2)
assert qfast(L)==sc(r,-F(1,3))
# Formal shell relation: QL=-2K-t R/3=-2(K-t R/12)-2t R/4
assert -F(1,3)==2*F(1,12)-F(2,4)
# Raw exact formal endpoint comm = 2t/3 * (K-t R/12).
assert -F(1,18)==-F(2,3)*F(1,12)
print('PASS nonzero P2, independent K/deltaP2/R, exact shell correction and raw commutator cancellation')
print('Scope: finite algebra/rank only; actual shell source and exact Hom required')
