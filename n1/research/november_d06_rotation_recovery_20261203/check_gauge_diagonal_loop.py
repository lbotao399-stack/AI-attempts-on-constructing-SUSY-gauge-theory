from fractions import Fraction as Q
from itertools import product

def trace_word(word):
    ans=0
    for take in product([0,1],repeat=len(word)):
        mask=0; s=1
        for k,b in zip(word,take):
            if b:
                j=abs(k)-1
                s*=(-1)**sum((mask>>i)&1 for i in range(j+1,4))
                s*=1 if k>0 else -1
                mask^=1<<j
        if mask==0: ans+=4*s
    return ans

def rev(w): return tuple(-i for i in w[::-1])
P=(1,-2,-1,2); R=(2,-1,-2,1)
checks=0
for w in (P,rev(P),R,rev(R)):
    assert trace_word(w)==-8; checks+=1
mat=[[trace_word(p+q) for q in (R,rev(R))] for p in (P,rev(P))]
assert mat==[[64,-32],[-32,64]]; checks+=4
assert Q(sum(map(sum,mat)),2**8)==Q(1,4); checks+=1
assert -Q(1,2)*Q(1,4)*Q(1,3)==-Q(1,24); checks+=1
assert Q(1,2)**2-Q(1,24)==Q(5,24); checks+=1

def step(x,k,N):
    j=abs(k)-1
    return tuple((a+(1 if k>0 else -1))%N if i==j else a for i,a in enumerate(x))
def path(w,N):
    z=(0,)*4
    es=[]; sites=[z]
    for k in w:
        y=step(z,k,N)
        es.append(tuple(sorted((z,y))))
        sites.append(y); z=y
    assert z==(0,)*4
    return es,sites
for N in (6,8,10,12):
    pe,ps=path(P,N); qe,qs=path(R,N); es=pe+qe
    assert len(set(es))==8 and set(ps[:-1])&set(qs[:-1])=={(0,)*4}; checks+=1
    ds=lambda x:(x[0]-x[1])%N
    assert [ds(x) for x in ps]==[0,1,2,1,0]; checks+=1
    assert [ds(x) for x in qs]==[0,N-1,N-2,N-1,0]; checks+=1
    # Enumerate all 8-step closed directed tours using each undirected edge once,
    # distinguish cyclic roots by the ordered sequence of traversed vertices.
    tours=[]
    def dfs(start,x,used,vertices):
        if len(used)==8:
            if x==start: tours.append(tuple(vertices))
            return
        for i,(a,b) in enumerate(es):
            if i not in used and x in (a,b):
                y=b if x==a else a
                dfs(start,y,used|{i},vertices+[y])
    for z in set(ps+qs): dfs(z,z,set(),[z])
    target=set()
    for p,q in product((P,rev(P)),(R,rev(R))):
        v=path(p+q,N)[1][:-1]
        for j in range(8):
            r=v[j:]+v[:j]
            target.add(tuple(r+[r[0]]))
    assert len(tours)==32 and len(set(tours))==32 and set(tours)==target; checks+=32
# Tail price: for an abstract M>0 satisfying t^2<=r^10/(96M),
# test conservative rational t choices.
for r in map(Q,[Q(1,8),Q(1,16),Q(1,32)]):
    for M in (18,64,1024):
        t=r**10/(96*M)
        assert t<=r/2 and 2*M*(t/r)**10<=t**8/48; checks+=1
print(f"{checks} exact Clifford, figure-eight tour, normalization and tail checks passed")
