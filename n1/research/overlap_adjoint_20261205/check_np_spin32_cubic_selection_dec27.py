"""Exact SU(2) gauge-singlet and Spin(4) engineering-dimension selection.
Finite exterior algebra and tensor characters only; not an interacting calculation.
Conventions: left gluino R=+1, right gluino R=-1, left supercharge R=-1.
"""
from itertools import combinations, permutations, product
from collections import Counter
import sympy as s

# 6 Grassmann generators lambda^a_{alpha}, color a=0,1,2, spin alpha=0,1.
mons=list(combinations(range(6),3)); idx={m:i for i,m in enumerate(mons)}
def wedge(xs):
    if len(set(xs)) < len(xs): return None,0
    inv=sum(xs[i]>xs[j] for i in range(len(xs)) for j in range(i+1,len(xs)))
    return tuple(sorted(xs)), (-1)**inv
def exterior_action(A):
    M=s.zeros(len(mons))
    for j,m in enumerate(mons):
        for k,x in enumerate(m):
            for y in range(6):
                if A[y,x]:
                    mm,sg=wedge(m[:k]+(y,)+m[k+1:])
                    if sg:M[idx[mm],j]+=sg*A[y,x]
    return M
def eps(a,b,c):
    if len({a,b,c})<3:return 0
    return (-1)**sum((a,b,c)[i]>(a,b,c)[j] for i in range(3) for j in range(i+1,3))
gauge=[]
for k in range(3):
    A=s.zeros(6)
    for a,b,spin in product(range(3),range(3),range(2)):
        A[2*a+spin,2*b+spin]=eps(k,a,b)
    gauge.append(exterior_action(A))
null=s.Matrix.vstack(*gauge).nullspace()
assert len(null)==4
N=s.Matrix.hstack(*null)
H=s.diag(*[1,-1]*3)
h=exterior_action(H)
weights=Counter()
for wt in range(-3,4,2):
    weights[wt]=len((h-wt*s.eye(20)).col_join(s.Matrix.vstack(*gauge)).nullspace())
assert weights == Counter({-3:1,-1:1,1:1,3:1})
# Explicit highest weight f_{abc} lambda^a_+ lambda^b_+ lambda^c_+.
v=s.zeros(20,1); wrong=s.zeros(20,1)
for a,b,c in permutations(range(3)):
    m,sg=wedge((2*a,2*b,2*c))
    v[idx[m]]+=eps(a,b,c)*sg
    wrong[idx[m]]+=sg
assert v[idx[(0,2,4)]]==6 and wrong==s.zeros(20,1)
assert all(G*v==s.zeros(20,1) for G in gauge)
# Spin lowering generates precisely all four independent singlets.
A=s.zeros(6)
for a in range(3): A[2*a+1,2*a]=1
L=exterior_action(A)
vs=[v]
for _ in range(3):vs.append(L*vs[-1])
assert s.Matrix.hstack(*vs).rank()==4 and L*vs[-1]==s.zeros(20,1)

# Tensor-product characters of SU(2)_L x SU(2)_R in twice-spin conventions.
def tens(a,b):
    r=Counter()
    for (l1,r1),m1 in a.items():
        for (l2,r2),m2 in b.items():
            for l in range(abs(l1-l2),l1+l2+1,2):
                for rr in range(abs(r1-r2),r1+r2+1,2):
                    r[l,rr]+=m1*m2
    return r
def vr(l,r):return Counter({(l,r):1})
def tt(*a):
    x=vr(0,0)
    for y in a:x=tens(x,y)
    return x
O=vr(4,0);QL=vr(1,0);QR=vr(0,1)
assert tens(O,QL)==Counter({(3,0):1,(5,0):1})
assert tens(O,QR)==Counter({(4,1):1})
FL,FR,D,Lam,Bar=map(lambda t:vr(*t),[(2,0),(0,2),(1,1),(1,0),(0,1)])
# Lorentz multiplicities before distinguishing which factor is differentiated.
cases={f"{f} D {g}":tt(F,D,Y) for f,F in [('F+',FL),('F-',FR)] for g,Y in [('lambda',Lam),('barlambda',Bar)]}
assert [k for k,v in cases.items() if v[(3,0)]]==['F+ D barlambda']
assert all(not v[(5,0)] for v in cases.values())
assert [k for k,v in cases.items() if v[(4,1)]]==['F+ D lambda']
# Triples with 1 or 2 right spinors do not contain (3,0) or (5,0), regardless
# of color/Grassmann restrictions; all-left exterior result above is exact.
for spins in [(Lam,Lam,Bar),(Lam,Bar,Bar),(Bar,Bar,Bar)]:
    assert not tt(*spins)[(3,0)]
for spins in product((Lam,Bar),repeat=3):
    assert not tt(*spins)[(5,0)] and not tt(*spins)[(4,1)]
# Lower F lambda has (3,0) but R=+1 cannot match R=-1 modulo 4.
assert tt(FL,Lam)[(3,0)]==1 and (1-(-1))%4!=0
assert (3-(-1))%4==0 and 3 != -1
print("PASS: gauge kernel dimension 4, one Sym^3 left spin; f lambda+^3 = 6 exterior monomial")
print("PASS: Q_L target (3,0)+(5,0) twice-spins; only F+ D barlambda and cubic left singlet in (3,0)")
print("PASS: opposite Q_R target (4,1); no cubic gluino channel")
