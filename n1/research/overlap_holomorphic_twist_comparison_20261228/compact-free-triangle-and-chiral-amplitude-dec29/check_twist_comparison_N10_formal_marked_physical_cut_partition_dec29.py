"""Exact projective UV-facet moments and actual formal triangle omission diagnostic."""
from fractions import Fraction as F
import hashlib, pathlib, runpy
from math import factorial
p=pathlib.Path(__file__).with_name("check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py")
src=p.read_bytes()
expected="5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8"
assert hashlib.sha256(src).hexdigest()==expected
z=(F(0),F(0)); a=(F(1),F(0)); b=(F(0),F(1)); c=(F(1,3),F(1,3))
# t12 min has vertices a,b,c; t13 min z,b,c; t23 min z,a,c.
def moments(verts):
    x,y,w=verts
    area=abs((y[0]-x[0])*(w[1]-x[1])-(y[1]-x[1])*(w[0]-x[0]))/2
    return area,area*sum(u[0] for u in verts)/3,area*sum(u[1] for u in verts)/3
m12,m13,m23=[moments(tri) for tri in [(a,b,c),(z,b,c),(z,a,c)]]
assert m12==(F(1,6),F(2,27),F(2,27))
assert m13==(F(1,6),F(1,54),F(2,27))
assert m23==(F(1,6),F(2,27),F(1,54))
assert tuple(map(sum,zip(m12,m13,m23)))==(F(1,2),F(1,6),F(1,6))
assert m12[1]/F(1,6)==m12[2]/F(1,6)==F(4,9)
ns=runpy.run_path(str(p))
add,sc,delta,W,h1,h2=[ns[k] for k in ("add","sc","delta","W","h1","h2")]
H=add(sc(h1,-2),sc(h2,-1))
assert delta(H)
W_aux=add(W,sc(H,F(4,9)))
assert delta(W_aux)==sc(delta(H),F(4,9))
assert delta(W_aux)
print("PASS physical-cut first moment fraction 4/9 and aux-only residual",len(delta(W_aux)),"monomials")
print("Scope: UV-projective formal triangle partition; no actual physical marked homotopy claimed.")
