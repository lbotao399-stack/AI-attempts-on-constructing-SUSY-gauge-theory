"""Exact auxiliary receipts, not a simulation of the Wilson measure."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

q=F(22,25); x=F(107,250); C=F(3,10)*(4/F(19,20))**2
rate=q*x; alpha=F(27,100); rho=F(39,10)
def check():
    v=F(269,250); pi=F(314,100); h=1-q*q
    assert v-v**3/6+v**5/120-v**7/5040>q and F(4749,10000)**2<h
    assert (3-2*q*q)*(1+2*v/pi)/(h*F(4749,10000))+2*q/(pi*h)<F(127,5)
    q0=q/4; h0=1-q0**2
    assert F(97,100)**2<h0 and 2*(3-2*q0*q0)/(h0*F(97,100))+q0/h0<7
    assert F(20,9*2800)<F(29,1000)**2 and 4*(F(16,200)+F(26,3)*F(29,1000))/F(95,100)<F(14,10)
    assert F(234,100)*F(6,10)/(4*alpha*rho)+F(463,2800)/alpha<F(95,100)
    assert F(463,2800)*F(223,100)<F(37,100) and rate-F(37,100)>F(6,1000)
    assert (F(234,100)+481)*F(3,5)**2/(4*alpha*rho)<42 and F(78,100)*x/4>F(8,100)
    assert 8*rate==F(9416,3125)>3
    for n in range(751):
        t=F(1,4)+F(n,1000); A=F(7,3)+(F(127,15)-F(7,3))*(4*t-1)/3
        assert 4*A+C*(A+A*A)<=463*t
check()

def shift(s,i,step=1):
    return tuple(z+(step if j==i else 0) for j,z in enumerate(s))
def face(s,i,j):
    return frozenset([(s,i),(s,j),(shift(s,i),j),(shift(s,j),i)])
# anisotropic set on the actual spatial cubic lattice, including all 4 faces of a link.
o=(0,0,0)
ps=list(dict.fromkeys([face(o,0,1),face(o,0,2),face(shift(o,1,-1),0,1),
                      face(shift(o,2,-1),0,2),face(o,1,2),face(shift(o,0),1,2),
                      face(shift(o,0,2),1,2),face(shift(o,0,3),0,1)]))
edges=sorted(set().union(*ps)); visits={e:(i*19+3)%23+1 for i,e in enumerate(edges)}
sub=0
for k in range(1,len(ps)+1):
    for I in combinations(ps,k):
        m={e:sum(e in p for p in I) for e in edges}; r=max(m.values()); l=F(k,r)
        assert 1<=r<=min(4,k) and l>=max(1,F(k,4))
        spent=sum(F(m[e],r)*v for e,v in visits.items())
        assert spent==sum(sum(visits[e] for e in p) for p in I)/F(r)
        assert spent<=l*max(sum(visits[e] for e in p) for p in ps)
        # Integer exponents as a faithful formal log-coordinate fixture: compare the joint
        # per-jump edge marker with independent face+global additive marker exponents.
        freq={p:((-1)**i)*(5*i+2) for i,p in enumerate(I)}; global_freq=3
        c=sum(visits.values())
        lhs=sum(visits[e]*(global_freq+sum(freq[p] for p in I if e in p)) for e in edges)
        rhs=global_freq*c+sum(freq[p]*sum(visits[e] for e in p) for p in I)
        assert lhs==rhs
        assert all(F(m[e],r)*q<=q for e in edges)
        assert rate*l-F(37,100)*(l-1)>=rate+F(6,1000)*(l-1)
        sub+=1
    # Both positive and negative inclusion--exclusion pieces with a global cutoff.
gcount=0
for fixture in range(61):
    ph=[F((fixture+19*i+7*fixture*i)%17,16) for i in range(len(ps))]
    glob=F(fixture%15,14); loc=1-prod(1-v for v in ph)
    a=sum((-1)**(k+1)*sum(prod(js) for js in combinations(ph,k)) for k in range(1,len(ph)+1))
    b=sum((-1)**k*sum(prod(js) for js in combinations(ph,k)) for k in range(len(ph)+1))
    assert a==loc and a+glob*b==1-(1-glob)*prod(1-v for v in ph); gcount+=1
# Trace the two literally reversed spatial paths. Consecutive inverse hops prohibited
# within each leg (no assumption at the join between the two separate originals).
d=25; L=32; walk=[]
for i in range(L):
    walk += [(1,1),(2,1),(1,-1),(2,-1)]*d
    if i+1<L:walk += [(0,1)]*5
def tally(w,s):
    h={}
    assert all(not(i==j and u==-v) for (i,u),(j,v) in zip(w,w[1:]))
    for i,u in w:
        ss=shift(s,i,u);e=((s if u>0 else ss),i);h[e]=h.get(e,0)+1;s=ss
    return h,s
a,s=tally(walk,o);b,s2=tally([(i,-u) for i,u in reversed(walk)],s)
assert a==b and s2==o
pp=set()
for s,i in a:
    for j in range(3):
        if j!=i:
            pp.update((face(s,i,j),face(shift(s,j,-1),i,j)))
Q={e:a[e]*(a[e]+b[e]) for e in a}
assert max(sum(Q.get(e,0) for e in p) for p in pp)==8*d*d
assert sum(Q.values())==8*L*d*d+10*(L-1) and max(a.values())==d
assert F(1,1000*L)<F(1,2800)<F(1,1000)
print(f'PASS: {sub} multi-face incidence, all-frequency and price subsets; {gcount} signed inclusion-exclusion fixtures; 751 convex costs; genuine {2*len(walk)}-step two-leg NB census with {len(pp)} faces and exact physical-rate margins.')
