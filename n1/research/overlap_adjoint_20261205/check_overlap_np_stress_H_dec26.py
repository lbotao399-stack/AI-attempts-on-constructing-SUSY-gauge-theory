from itertools import permutations,product,combinations
from fractions import Fraction as F
p2=list(combinations(range(4),2))
def inv(p):return (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def basis(s):return [(1,0,0,0,0,s),(0,1,0,0,-s,0),(0,0,1,s,0,0)]
def tr(M):return sum(M[i][i] for i in range(len(M)))
def char_hodge(p,s,e):
    M=[]
    for i,j in p2:
        v=[0]*6
        a,b=p[i],p[j]
        v[p2.index(tuple(sorted((a,b))))]=s[i]*s[j]*(1 if a<b else -1)
        M.append(v)
    B=basis(e);R=[]
    for c in B:
        Mc=[sum(M[j][i]*c[j] for j in range(6)) for i in range(6)]
        R.append([F(dot(b,Mc),2) for b in B])
    R=tuple(zip(*R))
    q=[next(j for j in range(3) if R[j][i]) for i in range(3)]
    sig=[R[q[i]][i] for i in range(3)]
    E=sum(i==q[i] for i in range(3))-1
    T=sum(sig[i]*sig[j] for i,j in combinations(range(3),2) if {q[i],q[j]}=={i,j})
    return tr(R),E,T
chars=[]
for p in permutations(range(4)):
    for s in product((-1,1),repeat=4):
        if inv(p)*s[0]*s[1]*s[2]*s[3]!=1:continue
        cp,Ep,Tp=char_hodge(p,s,1);cm,Em,Tm=char_hodge(p,s,-1)
        D=sum(i==p[i] for i in range(4))-1
        X=sum(s[i]*s[j] for i,j in p2 if {p[i],p[j]}=={i,j})
        assert cp*cm==D+X
        chars.append((1,cp,cm,Ep,Em,Tp,Tm,D,X))
assert len(chars)==192
for i in range(7,9):
    for j in range(9):
        assert F(sum(a[i]*a[j] for a in chars),192)==int(i==j)
print("PASS: (1,1) restricted as inequivalent irreducibles diag3 and off6; orthogonal to spin2 E/T, Lambda±, scalar.")
