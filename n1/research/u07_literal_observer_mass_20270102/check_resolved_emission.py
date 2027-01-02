"""Exact finite diagnostics only: resolved gas, log refinement, restored owners."""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, prod as intprod

def mul(a,b):
    c={}
    for (I,O),v in a.items():
      for (J,P),w in b.items():
        if I&J or O&P: continue
        # All labels here odd; move marked labels ahead of exterior slots,
        # then canonicalize within each bank factor's two lists.
        parity=len(O)*len(J)+sum(i>j for i in I for j in J)+sum(o>p for o in O for p in P)
        k=(I|J,O|P)
        c[k]=c.get(k,F(0))+(-1)**parity*v*w
    return {k:v for k,v in c.items() if v}
unit={(frozenset(),frozenset()):F(1)}
def add(a,b):
    c=a.copy()
    for k,v in b.items(): c[k]=c.get(k,F(0))+v
    return {k:v for k,v in c.items() if v}
def scale(a,s): return {k:s*v for k,v in a.items() if s*v}
def prod(xs):
    a=unit
    for x in xs: a=mul(a,x)
    return a
def sums(xs):
    a={}
    for x in xs:a=add(a,x)
    return a
def gas(xs,h):
    out=[{} for _ in range(h+1)]
    for d in range(h+1):
      out[d]=sums(prod(xs[i][1] for i in I)
        for I in combinations(range(len(xs)),d)
        if all(not xs[i][0]&xs[j][0] for i,j in combinations(I,2)))
    return out
def connected(n,edges):
    if not n:return False
    S={0}
    while True:
      T=S|{x for i,j in edges if i in S or j in S for x in (i,j)}
      if S==T:return len(S)==n
      S=T
def ursell(xs):
    n=len(xs)
    es=[(i,j) for i,j in combinations(range(n),2) if xs[i]&xs[j]]
    return sum((-1)**len(E) for mask in range(1<<len(es))
       if connected(n,E:=[e for k,e in enumerate(es) if mask>>k&1]))
def epre(xs,n):
    return sums(scale(prod(xs[i][1] for i in t),F(ursell([xs[i][0] for i in t]),factorial(n)))
      for t in product(range(len(xs)),repeat=n))
def pmul(a,b,h):
    return [sums(mul(a[i],b[d-i]) for i in range(d+1)) for d in range(h+1)]
def loggas(g,h):
    u=g[:];u[0]={}
    p=[unit]+[{}]*h
    ans=[{} for _ in range(h+1)]
    for j in range(1,h+1):
      p=pmul(p,u,h)
      ans=[add(a,scale(b,F((-1)**(j+1),j))) for a,b in zip(ans,p)]
    return ans
def val(i,j,k):return {(frozenset([i]),frozenset([j])):F(k)}
cases=0
for X,Y,Z in product([frozenset([0]),frozenset([1]),frozenset([0,1])],repeat=3):
    group=[(X,[val(0,0,2),val(1,1,-3)]),(Y,[val(1,2,4),val(2,2,5)]),(Z,[val(3,3,-6),unit])]
    g=[(S,sums(V)) for S,V in group]
    r=[(S,v) for S,V in group for v in V]
    h=3
    assert gas(g,h)==gas(r,h)
    A=loggas(gas(g,h),h);B=loggas(gas(r,h),h)
    assert A==B
    for n in range(1,h+1):
        assert epre(g,n)==epre(r,n)==A[n]
        cases+=1
# restored owner full physical graph diagnostic, disjoint marked bank factors
# and original per-type factorial; repeated copies may be scalar or nilpotent.
count=0
flags=[({0},val(0,0,2)),({3},val(1,1,3))]
corr=[({0,1},unit),({2,3},val(2,2,7)),({0,3},val(3,3,11)),({0,1,2,3},unit)]
for ms in product(range(3),repeat=len(corr)):
    occ=[(S,V,('F',i)) for i,(S,V) in enumerate(flags)]
    occ += [(S,scale(V,-1),('C',i)) for i,((S,V),m) in enumerate(zip(corr,ms)) for _ in range(m)]
    whole=scale(prod(v for _,v,_ in occ),F(1,intprod(factorial(m) for m in ms)))
    seen=set();A=[]
    for i in range(len(occ)):
      if i in seen:continue
      Q={i}
      while True:
        T=Q|{j for j in range(len(occ)) if any(occ[j][0]&occ[k][0] for k in Q)}
        if T==Q:break
        Q=T
      seen|=Q
      assert any(occ[j][2][0]=='F' for j in Q)
      counts={k:sum(occ[j][2]==('C',k) for j in Q) for k in range(len(corr))}
      assert all(v in (0,ms[k]) for k,v in counts.items())
      A.append(scale(prod(occ[j][1] for j in sorted(Q)),F(1,intprod(factorial(m) for m in counts.values()))))
    assert whole==prod(A)
    count+=1
print(f'PASS: {cases} exact gas/log/tuple coefficients, {count} restored-owner factorial/exterior cases')
