"""Independent exact cyclic closed-twist contractions, including collision, large mixing, frozen limits, and true small denominators."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
from functools import reduce
from operator import xor
G=range(8);one=lambda:[F(i==0) for i in G]
def conv(a,b):return [sum(a[x]*b[x^y] for x in G) for y in G]
def cyc(rows):return reduce(conv,rows,one())
def ch(k,i):return (-1)**((k&i).bit_count()%2)
def spec(a):return [sum(a[i]*ch(k,i) for i in G) for k in G]
nr=sm=0
def verify(rows,seed,enum):
    global nr,sm
    pp=[[F(a,sum(aa)) for a in aa] for aa in rows]
    B=len(pp);Z=cyc(pp)[0];sq=[[p*p for p in a] for a in pp]
    rr=list(map(spec,pp));uu=list(map(spec,sq))
    D=sum(prod(r[k] for r in rr) for k in G)
    collision=8*sum(prod(r[k] for r in uu) for k in G)/D**2
    assert D==8*Z and collision==cyc(sq)[0]/Z**2 and 0<=collision<=1
    if enum:
        ws=[prod(pp[i][x] for i,x in enumerate((*ds,reduce(xor,ds,0))))
            for ds in product(G,repeat=B-1)]
        assert sum(ws)==Z and sum(w*w for w in ws)/Z**2==collision
    # Explicit single/two posterior marginals from independently convolving the complement.
    opt=[max(((abs(r[k]),i) for i,r in enumerate(rr)),default=(0,0)) for k in G]
    tau=max(prod(v for v,i in sorted((abs(r[k]),i) for i,r in enumerate(rr))[2:]) for k in range(1,8))
    for i,j in combinations(range(B),2):
        rest=cyc([p for l,p in enumerate(pp) if l not in (i,j)])
        joint=[[pp[i][u]*pp[j][v]*rest[u^v]/Z for v in G] for u in G]
        fi=[(u*u+3*seed+7*i*u)%19-9 for u in G]
        fj=[(v*v+7*seed+3*j*v)%19-9 for v in G]
        p_i=[sum(x) for x in joint];p_j=[sum(row[v] for row in joint) for v in G]
        ef=sum(p*x for p,x in zip(p_i,fi));eg=sum(p*x for p,x in zip(p_j,fj))
        cov=sum(joint[u][v]*fi[u]*fj[v] for u,v in product(G,repeat=2))-ef*eg
        if tau<=F(1,32):
            assert all(p>=q/2 for p,q in zip(p_i,pp[i]))
            H_i=sum(p*v*v for p,v in zip(pp[i],fi));H_j=sum(p*v*v for p,v in zip(pp[j],fj))
            # 7*tau/D with D>=1-7*tau, plus the product of the two means.
            c=7*tau/(1-7*tau)
            assert cov*cov<=(c+c*c)**2*H_i*H_j
            sm+=1
        nr+=1
    return collision,Z
for B in (2,3,4,5,8):
    rows=[[1+(i+5+x*11+(i*x)%7)%17 for x in G] for i in range(B)]
    verify(rows,7,B<=5)
    verify([[1]*8 for i in range(B)],4,B<=5)
    # legal independent wall reference shifts preserving closure
    t=[(3*i+1)%8 for i in range(B)]
    rs=[[rows[i][x^t[i]^t[(i+1)%B]] for x in G] for i in range(B)]
    verify(rs,3,B<=4)
    assert cyc(rows)[0]==cyc(rs)[0]
# Frozen-compatible and frozen-incompatible modal choices are different; never assume D~1.
B=5;n=10**8
p=[[n if x==0 else 1 for x in G] for i in range(B)]
cc,z=verify(p,2,True); assert cc>1-F(1,10**10)
p[-1]=[n if x==1 else 1 for x in G]
ci,zi=verify(p,2,True); assert zi<F(1,10**6) and ci<F(1,3)
assert (4*F(109845,64000)-4)*F(3,4)>2
print(f'PASS: 17 exact posterior two-replica/character/closed-convolution tests, {nr} genuine two-cell Gram marginals, {sm} second-moment mixing inequalities, including tiny closure denominators and zero character means.')
