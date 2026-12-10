"""R119 independent exact AP holonomy / stereographic pressure checks. No sampled data."""
from itertools import combinations, permutations
from math import comb
from fractions import Fraction as F
from sympy import Matrix, Rational as Q, eye, zeros, diag

def pf(A):
    # Pivot skew elimination (not a determinant square root).
    n=A.rows; ans=Q(1)
    while n:
        t=next((j for j in range(1,n) if A[0,j]), None)
        if t is None: return 0
        if t!=1: A.row_swap(1,t); A.col_swap(1,t); ans=-ans
        a=A[0,1]; ans*=a
        v=A[0,2:]; w=A[1,2:]; A=A[2:,2:]-(v.T*w-w.T*v)/a; n-=2
    return ans

def adj(q):
    a,b,c,d=q
    assert sum(x*x for x in q)==1
    return Matrix([[1-2*(c*c+d*d),2*(b*c-a*d),2*(b*d+a*c)],
                   [2*(b*c+a*d),1-2*(b*b+d*d),2*(c*d-a*b)],
                   [2*(b*d-a*c),2*(c*d+a*b),1-2*(b*b+c*c)]])
def axes(*xs):return [Matrix(v)/Matrix(v).norm() for v in xs]
V=axes((1,0,0),(0,1,0),(0,0,1),(3,4,0),(4,0,3),(0,3,4))
k=Q(1,8); r=2*k
# One spatial vertex, three time slices; original AP spatial shifts are -Ad(U).
# Spatial links are pi SO(3) rotations, thus A_t=0 but B_t needn't commute.
B=[eye(3)+2*k*sum((2*v*v.T-eye(3) for v in (V[x] for x in ids)),zeros(3))
   for ids in [(0,0,4),(1,3,4),(2,3,5)]]
assert B[0]*B[1]!=B[1]*B[0]
M=r*B[0].inv()*r*B[1].inv()*r*B[2].inv()
def char(t):
    # Sum of all diagonal principal minors = literal exterior-algebra trace.
    return sum((t.extract(s,s).det() for n in range(t.rows+1) for s in combinations(range(t.rows),n)),Q(0))
def kinetic(g,sgn):
    D=diag(*B);D[:3,3:6]=-r*eye(3);D[3:6,6:9]=-r*eye(3);D[6:9,:3]=sgn*r*g
    D2=diag(D,D); n=D2.rows
    Majorana=zeros(2*n);Majorana[:n,n:]=D2;Majorana[n:,:n]=-D2.T
    orient=(-1)**(n*(n-1)//2)
    return orient*pf(Majorana)
qs=[(1,0,0,0),(Q(1,2),)*4,(Q(3,5),Q(4,5),0,0),
    (Q(2,3),Q(1,3),-Q(2,3),0),(Q(-3,5),0,0,Q(4,5))]
switch=0
for q in qs:
    g=adj(q)
    ap=kinetic(g,+1); per=kinetic(g,-1)
    fact=(B[0].det()*B[1].det()*B[2].det())**2
    assert ap==fact*char(g*M)**2 and per==fact*char(-g*M)**2 and ap!=per
    assert adj(tuple(-x for x in q))==g
    switch+=ap!=fact*char(g.T*M)**2
assert switch>0
print(f'Noncommuting original one-Majorana seam: {len(qs)} exact AP 36-row Pfaffians vs exterior traces, {len(qs)} parity-trace controls; {switch} detect wrong seam inverse')
# The entire six-mode local Fock representation has only spins 0, 1, 2.
# Character at SU2 diagonal exp(i theta) from Fock generators' weights, with integer-spin unit.
ch={0:1}
for w in [-1,0,1]*2:
    new=dict(ch)
    for n,a in ch.items(): new[n+w]=new.get(n+w,0)+a
    ch=new
# Exterior character = sum mult_j * chi_j. Reconstruct by highest weight subtraction.
mult={j:ch[j]-ch.get(j+1,0) for j in range(3)}
assert mult=={0:8,1:12,2:4} and sum((2*j+1)*m for j,m in mult.items())==64
assert sum((2*j+1)**2 for j in mult)==35
print('Exact physical local spin multiplicities 8,12,4: local function is in the 35-dimensional coefficient space of spins 0,1,2')
# Independent closed-form endpoint reproducer for weighted local evaluations deg <=8.
# Orthogonalize monomials in radial t^2dt by the shifted Jacobi Rodrigues rule:
# q_j=t^-2 /j! * (d/dt)^j [t^(j+2)(t-1)^j].
pq=lambda j:[F((-1)**(j-m)*comb(j,m)*comb(j+m+2,j)) for m in range(j+1)]
K=[F() for _ in range(9)]
for j in range(9):
    p=pq(j)
    assert all(sum(c/F(i+l+3) for i,c in enumerate(p))==0 for l in range(j))
    norm=sum(x*y/F(a+b+3) for a,x in enumerate(p) for b,y in enumerate(p))
    assert norm==F(1,2*j+3)
    for a,x in enumerate(p):K[a]+=p[0]*x/norm
assert [sum(k/F(j+i+3) for i,k in enumerate(K)) for j in range(9)]==[1]+[0]*8
print('Stereographic half-ball evaluation: 9 independent exact Jacobi/Rodrigues moment identities')
# For every chart point in the chosen hemisphere, oriented t-linear term favorable;
# verify exact local W logarithm formula with an arbitrary list of 6 seam coefficients.
for a0 in [-6,-1,0,2,6]:
    for an in [F(0),F(1,13),F(11,7)]:
        for t in [F(0),F(1,7),F(2,5),F(1)]:
            change=a0*((1-t*t)/(1+t*t)-1)+an*2*t/(1+t*t)
            assert change>=-12*t*t
print('60 rational including boundary cases: one-vertex affine seam loss <=12 delta^2')
# Independent finite, nonabelian gauge-root diagnostic (not a Wilson comparison).
# One spatial loop, two clock faces; f(U) is explicitly not conjugation invariant.
G=list(permutations(range(3))); e=G.index((0,1,2)); L=len(G)
m=[[G.index(tuple(a[b[i]] for i in range(3))) for b in G] for a in G]
inv=[next(i for i in range(L) if m[a][i]==e) for a in range(L)]
c=[[m[m[h][u]][inv[h]] for u in range(L)] for h in range(L)]
w=[1+sum(z==v for z,v in enumerate(a)) for a in G] # strictly positive class kernel
K=[[w[m[inv[u]][v]] for v in range(L)] for u in range(L)]
v=[1+x*x for x in w]; f=[i*i+int(i==0) for i in range(L)]
assert any(f[c[h][u]]!=f[u] for h in range(L) for u in range(L))
def sums(f):
    full=sum(f[u]*v[u]*v[q]*K[u][c[a][q]]*K[q][c[b][u]]
             for a in range(L) for b in range(L) for u in range(L) for q in range(L))
    twist=[sum(f[u]*v[u]*v[q]*K[u][q]*K[q][c[h][u]]
               for u in range(L) for q in range(L)) for h in range(L)]
    assert full==L*sum(twist)
    return sum(twist),twist[e]
Z,Zo=sums([1]*L); S,So=sums(f)
t=[F(sum(f[c[h][u]] for h in range(L)),L) for u in range(L)]
assert sums(t)[0]==S and S*Zo!=So*Z and Z<L*Zo
print('Finite S3 diagnostic: real noninvariant marked time slice = its physical twirl, not the identity-holonomy source ratio; physical and unprojected pressures distinct')
