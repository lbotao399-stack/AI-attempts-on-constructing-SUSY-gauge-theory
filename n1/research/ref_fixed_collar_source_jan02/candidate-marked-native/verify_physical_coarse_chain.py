from itertools import product
import sympy as s
I=s.I
P=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
G=[s.Matrix(3,3,lambda a,b:-2*s.LeviCivita(a,c,b)) for c in range(3)]
X=[I*p for p in P]
def mul(a,b): return [a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[0]*b[2]+a[2]*b[0],a[0]*b[3]+a[1]*b[2]+a[2]*b[1]+a[3]*b[0]]
def inv(a):
    z=s.zeros(a[0].rows); y=[a[0].inv(),z,z,z]
    for i in (1,2,3): y[i]=-y[0]*mul(a,y)[i]
    return y
def arr(M,f,g): return [s.eye(M[0].rows),f,g,f*g]
from functools import lru_cache
@lru_cache(maxsize=None)
def pathjet(path,ef,eg,a,d,kind):
    M = G if kind==0 else X
    z=s.zeros(M[0].rows); out=[s.eye(M[0].rows),z,z,z]
    for e,sgn in path:
        h=arr(M,M[a] if e==ef else z,M[d] if e==eg else z)
        out=mul(out,h if sgn==1 else inv(h))
    return out[3]
# Every length up to 4 with 2 positive raw links, positive/negative orientation.
n=0
for ell in range(1,4):
 for path in product(list(product(range(2),[-1,1])),repeat=ell):
  for ef,eg in product(range(2),repeat=2):
   # product of colors d then a and complementary a then d
   da=sum(si*sj for k,(ei,si) in enumerate(path) for ej,sj in path[k+1:] if ei==eg and ej==ef)
   ad=sum(si*sj for k,(ei,si) in enumerate(path) for ej,sj in path[k+1:] if ei==ef and ej==eg)
   if ef==eg:
    da+=sum(e==ef and sg==-1 for e,sg in path)
    ad+=sum(e==ef and sg==1 for e,sg in path)
   for a,d in product(range(3),repeat=2):
    assert pathjet(path,ef,eg,a,d,0)==ad*G[a]*G[d]+da*G[d]*G[a]
   # raw field mixed derivative from exactly same fundamental path
   for d in range(3):
    vals=[]
    for b in range(3):
     q=0
     for a,c in product(range(3),repeat=2):
      f=s.trace(P[a]*pathjet(path,ef,eg,c,d,1))/(2*I)
      q+=f*G[c][a,b]
     vals.append(s.simplify(q))
    assert vals==[4*(ad-da)*int(b==d) for b in range(3)]
   n+=1
 print('path length',ell,'cumulative orientation cases',n,flush=True)
# Direct truncated binomial algebra on genuine flat involution and arbitrary exact ordered jets.
J=s.diag(1,-1); E=s.Matrix([[1,2],[3,4]]); F=s.Matrix([[5,7],[11,13]])
Wa=s.Matrix([[2,1],[4,3]]); Wd=s.Matrix([[3,4],[2,1]])
k=s.kronecker_product
Z=s.zeros(6); I6=s.eye(6); base=k(J,s.eye(3))
for d in range(3):
 got=s.zeros(2,6)
 for a in range(3):
    q=[base,k(E,G[a]),k(F,G[d]),k(Wa,G[a]*G[d])+k(Wd,G[d]*G[a])]
    y=mul(q,q);y[0]-=I6
    y2=mul(y,y)
    root=[I6-y[0]/2+3*y2[0]/8]+[-y[i]/2+3*y2[i]/8 for i in (1,2,3)]
    out=mul(q,root)
    mixed=out[3]/2
    for p,r in product(range(2),range(6)): got[p,r]+=mixed[3*p+a,r]
    assert out[1]/2==k((E-J*E*J)/4,G[a])
 M=(Wd-J*Wd*J)/4 - J*F*E/4 - F*(J*E+E*J)/4 + 3*J*(J*F+F*J)*(J*E+E*J)/16
 assert got==s.Matrix(2,6,lambda p,r:8*M[p,r//3]*int(r%3==d))
for d in range(3):
    Z=s.zeros(2)
    assert sum((X[c]*X[c]*X[d] for c in range(3)),Z)==-3*X[d]
    assert sum((X[d]*X[c]*X[c] for c in range(3)),Z)==-3*X[d]
    assert sum((X[c]*X[d]*X[c] for c in range(3)),Z)==X[d]
print('all exact path orientations, raw-field color contractions, flat involution jets, triple raw words passed')
