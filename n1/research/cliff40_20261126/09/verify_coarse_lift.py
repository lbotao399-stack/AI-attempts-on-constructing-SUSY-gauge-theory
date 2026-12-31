from fractions import Fraction as F
from functools import reduce
from itertools import product
I=(F(1),F(0),F(0),F(0))
def q(a,b,c,d):return tuple(map(F,(a,b,c,d)))
def mul(x,y):
 a,b,c,d=x; e,f,g,h=y
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def conj(x):a,b,c,d=x;return a,-b,-c,-d
def path(*args):return reduce(mul,args,I)
def rot(x):
 a,b,c,d=x
 return ((a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)),(2*(c*b+a*d),a*a+c*c-b*b-d*d,2*(c*d-a*b)),(2*(d*b-a*c),2*(d*c+a*b),a*a+d*d-b*b-c*c))
def norm2(x):return sum(a*a for a in x)
def d2(x,y):return norm2(tuple(a-b for a,b in zip(x,y)))
T=q(F(3,5),F(4,5),0,0); S=q(F(5,13),0,F(12,13),0); H=q(F(8,17),0,0,F(15,17))
assert mul(T,S)!=mul(S,T) and all(norm2(x)==1 for x in [T,S,H])
# 2-by-2 periodic lattice of two parent cells, two parallel rows; roots (0,0),(2,0).
# A universal cover with four fine x coordinates per period in x and 2 per y.
# Flat reference connection is I on every edge except x=3->4 crossing the periodic seam,
# where H carries a nontrivial holonomy. Arbitrary pure-gauge site frames multiply it.
p={(x,y):path(T if x%2 else I, S if y else I, H if x>=2 else I) for x in range(4) for y in range(2)}
def ref(x,y,nx,ny):
 if y==ny and (nx-x)%4==1:return H if x==3 else I
 if y==ny and (x-nx)%4==1:return conj(H) if nx==3 else I
 assert x==nx and abs(y-ny)==1
 return I
def edge(a,b):return path(p[a],ref(*a,*b),conj(p[b]))
def walk(vs):return path(*(edge(a,b) for a,b in zip(vs,vs[1:])))
roots=[(0,0),(2,0)]
def root(v):return roots[v[0]//2]
def forest(v):
 r=root(v)
 # root->(x,0)->(x,y), rooted path inside the cell.
 vs=[r]+([(v[0],0)] if r[0]!=v[0] else [])+([v] if v[1] else [])
 return walk(vs)
def tree_edge(a,b):return path(forest(a),edge(a,b),conj(forest(b)))
# Coarse flat lifted x edges corresponding to straight root paths, including winding.
V01=walk([(0,0),(1,0),(2,0)])
V10=walk([(2,0),(3,0),(0,0)])
assert path(V01,V10)==path(p[(0,0)],H,conj(p[(0,0)]))
assert path(V01,V10)!=I
# Check both rows, all positive x-edges, vertical edges, reverse oriented checks.
for x,y in product(range(4),range(2)):
 a=(x,y);b=((x+1)%4,y)
 V=I if x%2==0 else (V01 if x==1 else V10)
 assert tree_edge(a,b)==V
 assert tree_edge(b,a)==conj(V)
 a=(x,0);b=(x,1);assert tree_edge(a,b)==I
# Check every plaquette explicitly.
for x in range(4):
 nx=(x+1)%4
 assert walk([(x,0),(nx,0),(nx,1),(x,1),(x,0)])==I
print("all plaquettes exactly flat; all 8 horizontal and 4 vertical tree edges + reverse checks PASS")
print("coarse holonomy",path(V01,V10))
# Raw link comparison fails even at flat curvature, on inter-parent bond in upper row.
ra=edge((1,1),(2,1))
print("raw inter-parent link minus coarse V01 squared quaternion distance",d2(ra,V01))
assert d2(ra,V01)>0
# Independent root gauge transforms: set gauge per site as G_root for entire parent cell.
G=[path(S,T),path(H,S)]
def gv(a):return G[a[0]//2]
def edgeg(a,b):return path(gv(a),edge(a,b),conj(gv(b)))
def forestg(v):
 r=root(v); vs=[r]+([(v[0],0)] if r[0]!=v[0] else [])+([v] if v[1] else [])
 return path(*(edgeg(a,b) for a,b in zip(vs,vs[1:])))
for x,y in product(range(4),range(2)):
 a=(x,y);b=((x+1)%4,y)
 assert path(forestg(a),edgeg(a,b),conj(forestg(b)))==path(gv(a),tree_edge(a,b),conj(gv(b)))
print("independent root frame covariance PASS")
# Interpolation about the nonidentity V10, with actual perturbed SO3 link W=V10*T.
import sympy as s
w=s.symbols('w'); R=s.Matrix(rot(V10)); U=s.Matrix(rot(path(V10,T)))
assert R!=s.eye(3)
A=R+w*(U-R); B=R.T+w*(U.T-R.T)
assert A.T==B
# Interpolated open word with reverse orientation: 3 powers, cubic remainder.
P=(A*B*A).applyfunc(s.expand)
parts=[P.applyfunc(lambda a:a.coeff(w,d)) for d in range(4)]
assert parts[3]!=s.zeros(3)
assert (P-parts[0]-w*parts[1]-w*w*parts[2]-w**3*parts[3]).applyfunc(s.expand)==s.zeros(3)
assert all((P.diff(w,d).subs(w,0)/s.factorial(d)-parts[d]).applyfunc(s.expand)==s.zeros(3) for d in range(3))
print("nonidentity reference exact affine Taylor split PASS")
for t in [0,1,s.Rational(1,2)]:
 d=B.subs(w,t)-A.subs(w,t).inv(); h=s.trace(d.T*d)
 print("reverse transpose minus inverse, squared HS norm at w=",t,"=",h)
 assert (h==0)==(t in [0,1])
