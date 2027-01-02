"""SU(3) six creations, odd excess contacts and polarized recovery at rank one."""
from itertools import product, permutations
from math import factorial
import sympy as s

def pf(m):
    if m.rows == 0:
        return 1
    return sum((-1)**(j+1)*m[0,j]*pf(m.extract(t,t))
               for j in range(1,m.cols)
               for t in [[k for k in range(1,m.cols) if k != j]])

def pair(a,b):
    return s.Matrix([a,b]).row_join(s.Matrix([-s.conjugate(b),s.conjugate(a)]))

I=s.I
J=s.diag(*([s.Matrix([[0,1],[-1,0]])]*3))
assert pf(J)==1 and pf(-J)==-1
x,y,z=s.symbols("x y z")
lines=[s.Matrix.vstack(*(pair(a,b) for a,b in tup)) for tup in [
    [(1,I),(1+I,3),(2,-1)], [(0,1),(2,I+1),(I,0)], [(I,1),(0,2),(1,-I)],
    [(1,-I),(I,1),(1,0)], [(I,1),(2,0),(I-1,I)], [(0,1),(I,I-2),(4,1)]]]
hs=[(i+1)*s.eye(6)+sum((p*p.H for p in lines[2*i:2*i+2]),s.zeros(6)) for i in range(3)]
m=sum((h*t for h,t in zip(hs,(x,y,z))),s.zeros(6))*J
assert (m+m.T).expand()==s.zeros(6)
val=pf(m).expand().coeff(x*y*z)
bases=[[s.eye(6)[:,j:j+2] for j in (0,2,4)]*(i+1)+lines[2*i:2*i+2] for i in range(3)]
det=[s.Matrix.hstack(*q).det(method='domain-ge').expand() for q in product(*bases)]
assert min(det)==0 and val==sum(det) and val>=6*1*2*3
assert pf((x+y+z)*J).expand().coeff(x*y*z)==factorial(3)

# For each circle take the coefficient equations of the *whole* binary cubic.
# Unknowns consist of six quadratic coefficients and four pairs of linear ones.
def rank_test(k):
    cols=s.symbols('A:14')
    a=s.Matrix([sum(cols[3*i+j]*x**j*y**(2-j) for j in range(3)) for i in range(2)])
    v=s.Matrix([x,y])
    poss=[]
    for t in range(1,12):
        w=s.Matrix([[1,t+I*t*t],[t-I*t*t,-1]])
        b=(k*v).row_join(w*v).det().expand()
        if b==0 or any(s.cancel(b/d).is_number for d,_ in poss):
            continue
        poss.append((b,w))
        if len(poss)==4:
            break
    assert len(poss)==4
    eq=[]
    for i,(_,w) in enumerate(poss):
        scalar=x*cols[6+2*i]+y*cols[7+2*i]
        p=(w*v).row_join(a-k*v*scalar).det().expand()
        eq.extend(p.coeff(x,j).coeff(y,3-j) for j in range(4))
    mat=s.linear_eq_to_matrix(eq,cols)[0]
    curl=(k*v).row_join(a).det().expand()
    c=s.linear_eq_to_matrix([curl.coeff(x,j).coeff(y,3-j) for j in range(4)],cols)[0]
    assert mat.rank()==12==mat.col_join(c).rank()

for k in [s.eye(2),s.diag(2,-1),s.diag(1,0),s.Matrix([[0,1],[0,0]]),
          s.Matrix([[1,I],[-I,1]])]:
    rank_test(k)

# Transfer factors at c=(-1,0,1) and one order of formal differentiation.
v,t=s.symbols('v t',real=True)
assert s.expand_complex(sum(v*v*s.exp(I*t*j) for j in (-1,0,1))).simplify()==v*v*(1+2*s.cos(t))
# qZ' expanded in a basis with exactly one odd entry.
phi=s.symbols('p:3')
a=s.symbols('a:3')         # a_n
b=s.symbols('b:3')         # a_u
c=s.symbols('c:3')         # del_u phi
d=s.symbols('d:3')         # del_n phi
r=s.symbols('r:3')         # del_u a_n
l=s.symbols('l:3')         # del_n a_u
lhs=rhs=0
for i,j,h in permutations(range(3)):
    if j<h:
        lhs += r[i]*(phi[j]*phi[h]-v*v)
        rhs += (l[i]+(r[i]-l[i]))*(phi[j]*phi[h]-v*v)
    lhs += a[j]*c[i]*phi[h]
    rhs += (b[i]*d[j]+c[i]*a[j]-b[i]*d[j])*phi[h]
assert (lhs-rhs).expand()==0
print('mixed Pfaffian', val, 'paired determinants', len(det),
      'recovery rank 12 on 5 transfers, cubic derivative and six ordered cross terms OK')
