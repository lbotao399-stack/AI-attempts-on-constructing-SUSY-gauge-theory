"""The bidegree (12,12) upper bound with two even jets and a highest vector.

No project imports. Integer sparse elimination on a necessary system only.
"""
from collections import defaultdict
from itertools import product
from math import gcd, factorial, prod


def kill(pivots,v):
    while v:
        i = min(v)
        a = gcd(*v.values())
        if a>1:
            v = {j:c//a for j,c in v.items()}
        if i not in pivots:
            pivots[i] = v
            return
        w = pivots[i]
        a,b = v[i],w[i]
        v = {j:b*c for j,c in v.items()}
        for j,c in w.items():
            d = v.get(j,0)-a*c
            if d:
                v[j] = d
            else:
                v.pop(j,None)


def impose():
    spins = (3,1,2,1,3,1,1)
    columns = [u for u in product(*(range(2*s+1) for s in spins))
               if sum(u)==sum(spins) and u[-2]<=u[-1]]
    print("zero weight columns",len(columns),flush=True)
    pivots = {}
    for pair in (None,(0,1),(2,1),(2,3),(4,3),(1,5)):
        equations = defaultdict(lambda:defaultdict(int))
        for k,t in enumerate(columns):
            for u in sorted({t,t[:-2]+t[-2:][::-1]}):
                if pair is None:
                    for i,x in enumerate(u):
                        if x:
                            equations[u[:i]+(x-1,)+u[i+1:]][k] += x
                else:
                    i,j = pair
                    n = spins[i]*u[j]-u[i]
                    if n:
                        v = (u[i]+u[j]-1,)+tuple(x for m,x in enumerate(u) if m not in pair)
                        equations[v][k] += n
        for v in sorted(equations.values(),key=len):
            kill(pivots,{i:c for i,c in v.items() if c})
        print("after",pair,"dimension",len(columns)-len(pivots),flush=True)
    assert len(columns)-len(pivots)==1


def highest():
    w = sorted([(i,d-i) for d in range(1,4) for i in range(d+1)]+[(4,0)])
    coeff = defaultdict(int)
    def visit(L,terms,v):
        if not L:
            coeff[tuple(sorted(terms))] += v
            return
        a,b = L[0]
        for k in range(1,len(L)):
            i,j = L[k]
            s = a*j-b*i
            if s:
                visit(L[1:k]+L[k+1:],terms+[(a+i-1,b+j-1)],v*s*(-1)**(k-1))
    visit(w,[],1)
    vals = {k:c*prod(factorial(k.count(i)) for i in set(k)) for k,c in coeff.items() if c}
    assert sum(x for x,y in w)==14 and sum(y for x,y in w)==10
    k = min(vals,key=lambda w:(max(i+j for i,j in w),abs(vals[w]),w))
    print("words",w)
    print("nonzero products",len(vals))
    print("witness",k,vals[k])


if __name__=="__main__":
    highest()
    impose()
    print("PASS")
