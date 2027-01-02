"""Exact local owner ribbon component compiler and reverse disjoint-cover assembly.

Each owner has one nilpotent raw quadratic exponential; phase-project the
whole owner polynomial only after expanding the raw columns.  All raw/CAR
normal-order branches retain the physical origin and contraction path hull.
Use dependent physical coordinate excitation labels for a rational projector.
The model is a diagnostic of the exact finite compiler, not the continuum
full source or a substitute for the literal native source registry.
"""
from fractions import Fraction as F
from itertools import combinations, product
from collections import defaultdict
import random
N=6
P=[[F(i//2==j//2,2) for j in range(N)] for i in range(N)]
Q=[[F(i==j)-P[i][j] for j in range(N)] for i in range(N)]
def raw(i): return [((False,i),F(1)),((True,i^1),F(1 if i%2==0 else -1))]
def owner_choices(a,b,c):
    # raw pair nilpotent, owner exp=1+c raw_a raw_b
    out=[((),F(1))]
    for (l,m),(k,n) in product(raw(a),raw(b)):
      if ((1 if l[0] else -1)+(1 if k[0] else -1))%4==0:
        out.append(((l,k), c*m*n))
    return out
def span(i,j): return frozenset(range(min(i,j),max(i,j)+1))
def union_find_components(supports):
    unseen=set(supports); comps=[]
    while unseen:
      c={unseen.pop()}
      while True:
        hits={j for j in unseen if any(supports[j]&supports[i] for i in c)}
        if not hits: break
        c |= hits; unseen -= hits
      comps.append(frozenset(c))
    return comps
def apply_letters(word,supports):
    # word=((owner,label),...), label=(is_creation,physical_i).
    # state variables are ordered canonical (formal_slot, physical_origin).
    out=[((),F(1),dict(supports))]
    for o,(create,i) in reversed(word):
      nxt=[]
      for vars,c,sup in out:
        slot=i if create else N+i
        if all(v[0]!=slot for v in vars):
          sign=(-1)**sum(v[0]<slot for v in vars)
          nv=tuple(sorted(((slot,o),)+vars))
          nxt.append((nv,c*sign,sup))
        for k,(j,origin) in enumerate(vars):
          if create and j>=N: coeff=P[j-N][i]; pos=j-N
          elif not create and j<N: coeff=Q[i][j]; pos=j
          else: continue
          if not coeff: continue
          # actual physical contraction path belongs to both incident read hulls
          st=dict(sup); z=span(i,pos)
          st[o]=st[o]|z; st[origin]=st[origin]|z
          nxt.append((vars[:k]+vars[k+1:],c*(-1)**k*coeff,st))
      out=nxt
    return out
def records(owners,desc):
    sup={i:desc[i][0] for i in owners}
    for pick in product(*(desc[i][1] for i in owners)):
      w=tuple((i,l) for i,(word,c) in zip(owners,pick) for l in word)
      front=F(1)
      for _,c in pick: front*=c
      for vs,c,s in apply_letters(w,sup):
        yield tuple(v[0] for v in vs),c*front,s,union_find_components(s)
def partition(items):
    if not items:yield ();return
    a,*tail=items
    for pp in partition(tail):
      yield ((a,),)+pp
      for j,T in enumerate(pp):
        yield pp[:j]+(tuple(sorted((a,)+T)),)+pp[j+1:]
def mul_words(a,b):
    if set(a)&set(b):return (),F(0)
    return tuple(sorted(a+b)),F((-1)**sum(x>y for x in a for y in b))
rng=random.Random(7879); count=0; multicomps=0
for trial in range(100):
    n=3
    desc=[]
    for i in range(n):
      a,b=rng.sample(range(N),2)
      owner_seed=rng.randrange(N)
      support=frozenset((owner_seed,a,b))
      desc.append((support,owner_choices(a,b,F(rng.randrange(1,4),3))))
    glob=defaultdict(F)
    for word,c,s,cs in records(tuple(range(n)),desc):
      glob[word]+=c
      multicomps+=len(cs)>1
    # Compute each possible connected local coefficient, not merely copy the
    # global branches. Assemble only disjoint complete support covers.
    local={}
    for n0 in range(1,n+1):
      for inds in combinations(range(n),n0):
        acc=defaultdict(F)
        for w,c,s,cs in records(inds,desc):
          if len(cs)==1:
            X=frozenset().union(*s.values());acc[(X,w)]+=c
        local[inds]=[(X,w,c) for (X,w),c in acc.items() if c]
    out=defaultdict(F)
    for pp in partition(list(range(n))):
      for opts in product(*(local[g] for g in pp)):
        X=frozenset();w=();c=F(1)
        for Y,v,t in opts:
          if X&Y:c=0;break
          X=X|Y;w,z=mul_words(w,v);c*=t*z
        if c:out[w]+=c
    assert {k:v for k,v in glob.items() if v}=={k:v for k,v in out.items() if v},(trial,glob,out)
    count+=1
assert multicomps>0
print(f'{count} exact local neutral-ribbon compiler/disjoint-cover checks PASS, {multicomps} multi-component branches')
