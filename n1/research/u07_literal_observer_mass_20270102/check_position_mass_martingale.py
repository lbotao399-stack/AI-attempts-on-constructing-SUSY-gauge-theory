"""Exact rational finite label martingale diagnostics, noncommuting matrix products.
These are not physical RG data or a substitute for the stationary source proof."""
from fractions import Fraction as Q
from check_tilt_source import (mm,add,sc,ident,inv,tr)

def mv(A,v):return [sum(a*b for a,b in zip(row,v)) for row in A]
def vadd(v,w):return [a+b for a,b in zip(v,w)]
def vneg(v):return [-a for a in v]
def avg(v,w):return [(a+b)/2 for a,b in zip(v,w)]
def sq(v):return sum(x*x for x in v)
def dot(v,w):return sum(a*b for a,b in zip(v,w))
def H(i):
    h=ident(2);h[i%2][1-i%2]=Q(1,i+1);return h
P3=[[Q(1),Q(0),Q(0)],[Q(0),Q(1),Q(0)]]
U=tr(P3)
cases=0; max_eta2=Q(0)
for s,N in ((13,20),(20,28)):
    Lam={}; A={}; AB={}
    for j in range(s,N):
        Lam[j]=sc(Q(j+2,j+1),mm(H(j),inv(H(j+1))))
        l=Lam[j]; e=Q(1,j+1)
        AB[j]=[l[0]+[e],l[1]+[-e/2],[Q(0),Q(0),Q(1,9)]]
        # Actual child zero-read shape can change at order 1, while its
        # signed two-coordinate perturbation is O(e).
        d=[[Q(0),e/2,Q(0)],[-e/3,Q(0),Q(0)],[Q(1,5),Q(-1,6),Q(0)]]
        A[j]=(add(AB[j],d),add(AB[j],sc(-1,d)))
        assert mm(AB[j],U)==mm(U,Lam[j])
    # Noncommuting (no reordering accepted).
    assert mm(Lam[s],Lam[s+1])!=mm(Lam[s+1],Lam[s])
    E={s:P3}; prod=ident(2); amap=ident(3)
    for j in range(s,N):
        prod=mm(prod,Lam[j]);amap=mm(amap,AB[j])
        E[j+1]=mm(mm(inv(prod),P3),amap)
        assert mm(E[j+1],U)==ident(2)
        assert mm(E[j],AB[j])==mm(Lam[j],E[j+1])
    Phi={N:ident(2)}
    for j in range(N-1,s-1,-1):
        Phi[j]=mm(Lam[j],Phi[j+1])
        assert Phi[j]==sc(Q(N+1,j+1),mm(H(j),inv(H(N))))
    def M(j,v):return mv(mm(inv(Phi[j]),E[j]),v)
    for raw in ([Q(1),Q(0),Q(0)],[Q(0),Q(1),Q(0)],[Q(1),Q(1),Q(0)]):
        states=[raw]
        for j in range(N-1,s-1,-1):
            outputs=[]
            for v in states:
                m0=M(j+1,v); vv=[mv(a,v) for a in A[j]]
                m=[M(j,w) for w in vv]
                assert avg(*m)==m0             # exact conditional expectation
                dm=[vadd(x,vneg(m0)) for x in m]
                assert avg(*dm)==[Q(0),Q(0)]
                assert sum(dot(m0,x) for x in dm)==0
                assert (sq(m[0])+sq(m[1]))/2==sq(m0)+(sq(dm[0])+sq(dm[1]))/2
                # In this bounded example the conditional perturbation
                # costs at most fixed C/(j+1) times actual martingale norm.
                for d in dm:
                    assert sq(d)<=Q(16,(j+1)**2)*sq(m0)
                outputs+=vv;cases+=1
            states=outputs
        # Exact mean square of complete leaf set.
        bound=sq(M(N,raw))
        for j in range(N-1,s-1,-1):bound*=1+Q(16,(j+1)**2)
        assert sum(sq(M(s,w)) for w in states)/len(states)<=bound
print(f"{cases} exact conditional mean / square increment tests on noncommuting ordered matrices, all complete binary descendant leaves")
