"""Exact finite algebra and geometry checks; no gauge Monte Carlo or analytic proof."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, permutations, combinations_with_replacement
from math import factorial
import json

COUNTS = {}

@lru_cache(None)
def parts(items):
    if not items:
        return ((),)
    a, rest = items[0], items[1:]
    ans = []
    for p in parts(rest):
        ans.append(((a,),) + p)
        for j in range(len(p)):
            ans.append(p[:j] + ((a,) + p[j],) + p[j+1:])
    return tuple(ans)

def mean(v, w):
    return sum((a*b for a,b in zip(v,w)), F(0))

def cumulant(vectors, w):
    out = F(0)
    for pi in parts(tuple(range(len(vectors)))):
        term = F((-1)**(len(pi)-1) * factorial(len(pi)-1))
        for block in pi:
            vals = [F(1) for _ in w]
            for j in block:
                vals = [a*b for a,b in zip(vals,vectors[j])]
            term *= mean(vals,w)
        out += term
    return out

def pmul(a,b,cap):
    out={}
    for (i,j),x in a.items():
        for (k,l),y in b.items():
            key=(i+k,j+l)
            if sum(key)<=cap:
                out[key]=out.get(key,F(0))+x*y
    return {k:v for k,v in out.items() if v}

def plog(a,cap):
    x=dict(a); assert x.pop((0,0))==1
    p={(0,0):F(1)}; out={}
    for k in range(1,cap+1):
        p=pmul(p,x,cap)
        for key,v in p.items():
            out[key]=out.get(key,F(0))+F((-1)**(k+1),k)*v
    return out

def pf(mat):
    @lru_cache(None)
    def rec(indices):
        if not indices: return F(1)
        i=indices[0]; total=F(0)
        for k in range(1,len(indices)):
            j=indices[k]
            if mat[i][j]:
                total+=(-1)**(k+1)*mat[i][j]*rec(indices[1:k]+indices[k+1:])
        return total
    return rec(tuple(range(len(mat))))

states=[(F(3),F(1),F(4)),(F(5),F(-1,2),F(2)),(F(4),F(2,3),F(7))]
weights=[F(2,7),F(3,7),F(2,7)]
moments=[]; resolvents=[]
for a,b,c in states:
    det=a*c-b*b
    resolvents.append(((c/det,-b/det),(-b/det,a/det)))
    base={(0,0):F(1),(1,0):c/det,(0,1):a/det,(1,1):1/det}
    p={(0,0):F(1)}
    for _ in range(6): p=pmul(p,base,12)
    moments.append(p)
    assert p[(6,0)]==(c/det)**6
    assert p[(0,6)]==(a/det)**6
    assert p[(6,6)]==det**-6
    assert max(i for i,j in p)==max(j for i,j in p)==6
COUNTS["rank12_saturation"]=9

pf_count=0
for a,b,c in states:
    for d,e in [(F(0),F(0)),(F(1,5),F(-1,7)),(F(-1,8),F(1,9))]:
        # Physical Majorana orientation C=diag(J,...,J), rank12 per site.
        A=((a+d,b),(b,c+e))
        K=[[F(0) for _ in range(24)] for _ in range(24)]
        for i,j in product(range(24),repeat=2):
            si,ti=divmod(i,12); sj,tj=divmod(j,12)
            if ti//2==tj//2 and ti%2!=tj%2:
                K[i][j]=A[si][sj]*(1 if ti%2==0 else -1)
        assert pf(K)==((a+d)*(c+e)-b*b)**6
        # An orientation reversal changes numerator and denominator together.
        K[0],K[1]=K[1],K[0]
        for row in K: row[0],row[1]=row[1],row[0]
        assert pf(K)==-((a+d)*(c+e)-b*b)**6
        pf_count+=2
COUNTS["oriented_pfaffian"]=pf_count

moment={}
for w,p in zip(weights,moments):
    for k,v in p.items(): moment[k]=moment.get(k,F(0))+w*v
actual_log=plog(moment,6)

@lru_cache(None)
def g_values(word):
    # Cycle derivative of (1/2) Tr log(I+R delta); Tr_internal=12.
    ans=[]
    for R in resolvents:
        val=F(0)
        for tail in permutations(word[1:]):
            cycle=(word[0],)+tail
            term=F(6*(-1)**(len(word)-1))
            for j in range(len(cycle)):
                term*=R[cycle[j]][cycle[(j+1)%len(cycle)]]
            val+=term
        ans.append(val)
    return tuple(ans)

for n in range(1,7):
    for word in combinations_with_replacement((0,1),n):
        k=(word.count(0),word.count(1))
        direct=actual_log.get(k,F(0))*factorial(k[0])*factorial(k[1])
        via=F(0)
        for pi in parts(tuple(range(n))):
            via+=cumulant([g_values(tuple(sorted(word[j] for j in block))) for block in pi],weights)
        assert direct==via,(word,direct,via)
COUNTS["complete_mass_derivatives_with_collisions"]=27

for word in [(0,0,0),(0,0,1),(0,1,1),(1,1,1)]:
    q=[g_values((i,)) for i in word]
    c=mean(g_values(tuple(sorted(word))),weights)
    cov=F(0)
    for i in range(3):
        pair=tuple(sorted(word[j] for j in range(3) if j!=i))
        cov+=cumulant([q[i],g_values(pair)],weights)
    single=cumulant(q,weights)
    k=(word.count(0),word.count(1))
    direct=actual_log[k]*factorial(k[0])*factorial(k[1])
    assert direct==c+cov+single
    assert cov!=0 and single!=0
COUNTS["third_response_all_partitions"]=4

# Higher cumulants cannot be inferred from all pair covariances.
w=[F(1,4)]*4
signs=list(product((-1,1),repeat=2))
for beta in (1,3,11,100):
    q=[[F(1+s,beta) for s in values] for values in
       ([x for x,y in signs],[y for x,y in signs],[x*y for x,y in signs])]
    for i,j in ((0,1),(0,2),(1,2)): assert cumulant([q[i],q[j]],w)==0
    assert cumulant(q,w)==F(1,beta**3)
COUNTS["pairwise_independent_negative_controls"]=16

# Product-law cancellation, including repeated observables in either block.
cancel=0
for n in range(2,7):
    for cut in range(1,n):
        pw=[F(1,6),F(1,3),F(1,6),F(1,3)]
        vv=[]
        for j in range(n):
            vv.append([F((j+1)*(u if j<cut else v)+(j%3)) for u,v in product((0,1),repeat=2)])
        assert cumulant(vv,pw)==0
        cancel+=1
COUNTS["independent_cut_cumulant_cancellation"]=cancel

# MST cut and anchored length reserves on a wrapping metric.
def metric(a,b,side): return min(abs(a-b),side-abs(a-b))
def mst(points,side):
    edges=sorted((metric(points[i],points[j],side),i,j) for i in range(len(points)) for j in range(i))
    parent=list(range(len(points)))
    def root(i):
        while parent[i]!=i: i=parent[i]
        return i
    tree=[]
    for d,i,j in edges:
        x,y=root(i),root(j)
        if x!=y: parent[x]=y; tree.append((d,i,j))
    return tree

geom=0
for side in (3,5,7):
    for n in range(2,6):
        for points in combinations_with_replacement(range(side),n):
            tree=mst(points,side)
            D=max(metric(x,y,side) for x in points for y in points)
            edge=max(tree)
            assert edge[0]*(n-1)>=D
            adj=[[] for _ in points]
            skipped=False
            for e in tree:
                if e==edge and not skipped: skipped=True; continue
                _,i,j=e; adj[i].append(j); adj[j].append(i)
            component={edge[1]}; stack=[edge[1]]
            while stack:
                for j in adj[stack.pop()]:
                    if j not in component: component.add(j);stack.append(j)
            gap=min(metric(points[i],points[j],side) for i in component for j in range(n) if j not in component)
            assert gap>=edge[0]
            ell=sum(d for d,i,j in tree)
            assert ell<=(n-1)*D
            # Any anchor on the chosen paths is at distance <=ell from first root.
            for anchor in range(side):
                if metric(points[0],anchor,side)<=ell:
                    total=metric(points[0],anchor,side)+sum(metric(points[0],p,side) for p in points[1:])
                    assert total<=2*(n-1)*D
            geom+=1
COUNTS["wrapping_mst_and_anchor_reserves"]=geom

# A rational majorant certifies exp(6/31)<5/4 without floating arithmetic.
x=F(6,31); partial=sum((x**j/F(factorial(j)) for j in range(9)),F(0))
tail=x**9/F(factorial(9))/(1-x/F(10))
assert partial+tail<F(5,4)
assert F(5,4)**2<F(2)
COUNTS["analytic_disk_rational_majorants"]=2
print(json.dumps({"status":"PASS","checks":COUNTS,"total":sum(COUNTS.values())},indent=2))

