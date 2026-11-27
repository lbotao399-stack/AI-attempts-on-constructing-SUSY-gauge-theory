from fractions import Fraction as F
from itertools import product
from functools import reduce

# independent raw signed finite algebra, not a physical lattice acquisition.
# jet convention: (00,10,01,11); arithmetic in Q[l,t]/(l²,t²).
def mul(a,b):
    return (a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[0]*b[2]+a[2]*b[0],
            a[0]*b[3]+a[1]*b[2]+a[2]*b[1]+a[3]*b[0])
def inv(a):
    b=list(map(F,(1,0,0,0))); b[0]/=a[0]
    for i in (1,2,3): b[i]=-mul(a,b)[i]/a[0]
    assert mul(a,b)==(1,0,0,0)
    return b
def add(*rows): return tuple(sum(x) for x in zip(*rows))

U=((0,2,-1,3),(4,-1,3,2),(-1,4,2,-2))
V=((2,4,3,1),(-3,2,-4,5),(4,2,1,7))
D,N=map(lambda rows: tuple(F(x,3) for x in add(*rows)),(U,V))
true=mul(N,inv(D))[3]
def h(i,j,k,flip=False,drop=False):
    v,u,w=V[i],U[j],U[k]
    l,t=(2,1) if flip else (1,2)
    return ((0 if drop else v[3]*u[0]*w[0])
        -v[t]*u[l]*w[0]-v[l]*u[t]*w[0]-v[0]*u[3]*w[0]
        +2*v[0]*u[l]*w[t])
all_idx=tuple(product(range(3),repeat=3))
g=F(sum(U[i][0]*U[j][0]*U[k][0] for i,j,k in all_idx),27)
for rev in (False,True):
    assert F(sum(h(i,j,k,rev) for i,j,k in all_idx),27)/g==true
assert F(sum(h(i,j,k,drop=True) for i,j,k in all_idx),27)/g!=true
# Native matrix-source pattern: synthetic diagonal positive lift for exact formula.
def solve_jet(q):
    return inv((q,1,0,0))
p=(F(2,3),F(1,3))
params=((2,-1,2,5),(3,2,4,7)) # q, angle score, bare weight, mass multiplicity >=0
a,b,m,s=[] ,[],[],[]
UU,VV=[],[]
for (q,sc,w,mm) in params:
    G=solve_jet(q)
    A=tuple(x/2 for x in G)
    wt=mul((w,w*F(mm,2*q),0,0),(1,0,sc,0))
    UU.append(wt); VV.append(mul(wt,A))
    a.append(A[0]); b.append(A[1]); m.append(F(mm,2*q)); s.append(F(sc))
D2,N2=add(*UU),add(*VV)
p=tuple(F(u[0],D2[0]) for u in UU)
def E(*rows): return sum(p[i]*reduce(lambda a,b:a*b, (r[i] for r in rows),1) for i in range(2))
def ctr(x): return [v-E(x) for v in x]
assert mul(N2,inv(D2))[3]==E(ctr(b),ctr(s))+E(ctr(a),ctr(m),ctr(s))
assert E(ctr(b),ctr(s))!=0
print("raw signed/zero atom: both orders pass; omitted contact rejected:", true)
print("Schur score plus centered denominator:", mul(N2,inv(D2))[3])
# X=dl, Y=l*dt at l=1: XY=dl*dt+dt, YX=dl*dt.
def ordlift(rows):
    return tuple((a,b,c,d+c) for a,b,c,d in rows)
def order_moment(U,V):
    tot=F(0)
    for i,j,k in all_idx:
        v,u,w=V[i],U[j],U[k]
        tot+=v[3]*u[0]*w[0]-v[2]*u[1]*w[0]-v[1]*u[2]*w[0]-v[0]*u[3]*w[0]+2*v[0]*u[1]*w[2]
    return tot/27/g
assert order_moment(ordlift(U),ordlift(V))-order_moment(U,V)==mul(N,inv(D))[2]
print("noncommuting order difference equals normalized first contact:", mul(N,inv(D))[2])
