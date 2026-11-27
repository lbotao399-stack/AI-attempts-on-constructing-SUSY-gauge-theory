"""One-factor exact-rational skew reduction; small synthetic reference only."""
from dataclasses import dataclass
from fractions import Fraction as Q

def q(x):
    if type(x) not in (int,str,Q):raise TypeError("need exact rational scalar")
    return Q(x)

@dataclass(frozen=True)
class Step:
    p:Q
    pair:tuple
    rest:tuple
    row0:tuple
    row1:tuple

@dataclass(frozen=True)
class Fact:
    n:int
    steps:tuple
    remaining:tuple
    oriented_pivots:Q
    @property
    def corank(self):return len(self.remaining)
    @property
    def vacuum(self):return self.oriented_pivots if not self.corank else Q(0)

    def reduce_source(self,source):
        x=list(map(q,source))
        if len(x)!=self.n:raise ValueError("source shape mismatch")
        trail=[]
        for s in self.steps:
            u,v=(x[i] for i in s.pair)
            trail.append((u,v))
            for i,a,b in zip(s.rest,s.row0,s.row1):
                x[i]+=(b*u-a*v)/s.p
        return tuple(trail),tuple(x[i] for i in self.remaining)

    def corank2_dual(self):
        if self.corank!=2:raise ValueError("two null directions require exact corank two")
        basis=[]
        for index in self.remaining:
            u=[Q(i==index) for i in range(self.n)]
            for s in reversed(self.steps):
                i,j=s.pair
                u[i]+=sum((u[k]*b/s.p for k,b in zip(s.rest,s.row1)),Q(0))
                u[j]-=sum((u[k]*a/s.p for k,a in zip(s.rest,s.row0)),Q(0))
            basis.append(tuple(u))
        return tuple(basis)

    def fast_corank2(self):
        es=self.corank2_dual()
        def apply(u,v):
            u,v=tuple(map(q,u)),tuple(map(q,v))
            if len(u)!=self.n or len(v)!=self.n:raise ValueError("source shape mismatch")
            dot=lambda z,w:sum((a*b for a,b in zip(z,w)),Q(0))
            a,b=(dot(u,r) for r in es)
            c,d=(dot(v,r) for r in es)
            return self.oriented_pivots*(a*d-b*c)
        return apply

    def from_reduced(self,u,v):
        up,ut=u;vp,vt=v
        if self.corank>=4:return Q(0)
        if self.corank==2:
            return self.oriented_pivots*(ut[0]*vt[1]-ut[1]*vt[0])
        z=sum((a*d-b*c)/p.p for (a,b),(c,d),p in zip(up,vp,self.steps))
        return self.oriented_pivots*z

    def insertion(self,u,v):return self.from_reduced(self.reduce_source(u),self.reduce_source(v))

def factor(A):
    A=[list(map(q,r)) for r in A];n=len(A)
    if not n or n>32 or n%2 or any(len(r)!=n for r in A):
        raise ValueError("expected nonempty, even, small square matrix")
    if any(A[i][j]!=-A[j][i] for i in range(n) for j in range(n)):
        raise ValueError("not skew")
    ids=list(range(n));steps=[];prod=Q(1)
    while ids:
        n0=len(ids)
        pair=next(((i,j) for i in range(n0) for j in range(i+1,n0) if A[i][j]),None)
        if pair is None:break
        i,j=pair
        if (i+j-1)%2:prod=-prod
        rest=[k for k in range(n0) if k not in pair]
        p=A[i][j];row0=tuple(A[i][k] for k in rest);row1=tuple(A[j][k] for k in rest)
        steps.append(Step(p,(ids[i],ids[j]),tuple(ids[k] for k in rest),row0,row1))
        prod*=p
        A=[[A[k][l]+(row1[a]*row0[b]-row0[a]*row1[b])/p
            for b,l in enumerate(rest)] for a,k in enumerate(rest)]
        ids=[ids[k] for k in rest]
    return Fact(n,tuple(steps),tuple(ids),prod)

