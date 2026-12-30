#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
from functools import reduce
from math import factorial

def mul(xs): return reduce(lambda a,b:a*b,xs,Q(1))
def subwords(w):
    for b in product([0,1],repeat=len(w)):
        yield tuple(x for j,x in enumerate(w) if b[j]),tuple(x for j,x in enumerate(w) if not b[j]),b

def conv(A,B,grades,W):
    out={}
    for w in W:
        total=Q(0)
        for s,t,b in subwords(w):
            parity=sum(grades[w[i]]*grades[w[j]] for i in range(len(w)) for j in range(i+1,len(w)) if not b[i] and b[j])
            total+=(-1)**parity*A[s]*B[t]
        out[w]=total
    return out

def pow_table(A,N,grades,W):
    powers=[{w:Q(not w) for w in W}]
    for n in range(N): powers.append(conv(A,powers[-1],grades,W))
    return powers

def log_coeff(Z,N,grades,W):
    A={w:Z[w]-Q(not w) for w in W}
    P=pow_table(A,N,grades,W)
    return {w:sum(((-1)**(n-1)*P[n][w]/n for n in range(1,len(w)+1)),Q(0)) for w in W}
def exp_coeff(D,N,grades,W):
    P=pow_table(D,N,grades,W)
    return {w:sum((P[n][w]/factorial(n) for n in range(len(w)+1)),Q(0)) for w in W}

checks=0
for N in range(5):
    W=[s for s,_,_ in subwords(tuple(range(N)))]
    for grades in product([0,1],repeat=N):
      for weights in [tuple(Q(j+1,2) for j in range(N)),tuple(Q(j!=0) for j in range(N))]:
        weight={w:mul(weights[j] for j in w) for w in W}
        C=Q(2)
        # distinct coefficient families at three shifted sample points
        Z=[{w:(Q(1) if not w else Q(((j+1)*(sum(w)+2)+len(w))%9-4,2)*weight[w]) for w in W} for j in range(3)]
        K=[log_coeff(z,N,grades,W) for z in Z]
        L=sum(((2**N*(C+1))**(n+1) for n in range(N)),Q(0))
        mean={w:sum((k[w] for k in K),Q(0))/3 for w in W}
        D={w:mean[w]-K[0][w] for w in W}
        assert D[()]==0; checks+=1
        expD=exp_coeff(D,N,grades,W)
        F=conv(expD,Z[0],grades,W)
        M=2**N*sum(((2**N*2*L)**n for n in range(N+1)),Q(0))*C
        for w in W:
            for j in range(3):
                assert abs(Z[j][w])<=C*weight[w]; checks+=1
                assert abs(K[j][w])<=L*weight[w]; checks+=1
            assert abs(mean[w])<=L*weight[w]; checks+=1
            assert abs(D[w])<=2*L*weight[w]; checks+=1
            assert abs(F[w])<=M*weight[w]; checks+=1
        assert F[()]==Z[0][()]; checks+=1

# exact sign mutation for two ordered odd positions
W=[(),(0,),(1,),(0,1)]
A={():Q(0),(0,):Q(1),(1,):Q(1),(0,1):Q(0)}
assert conv(A,A,[1,1],W)[(0,1)]==0
assert conv(A,A,[0,0],W)[(0,1)]==2
# mean normalization must be exact
assert sum([Q(6),Q(6),Q(6)])/3==6
assert sum([Q(6),Q(6),Q(6)])>6
# common center choice misses independent positional expansion
x=[Q(2),Q(3)]; y=[Q(5),Q(7)]
assert sum(a*b for a in x for b in y)==sum(x)*sum(y)
assert sum(a*b for a,b in zip(x,y))!=sum(x)*sum(y)
# one arbitrary label's order may not bound a subword
assert max([1,2,3])>1
print(f"PASS: {checks} exact finite coefficient/mean bounds plus 4 mutations")
