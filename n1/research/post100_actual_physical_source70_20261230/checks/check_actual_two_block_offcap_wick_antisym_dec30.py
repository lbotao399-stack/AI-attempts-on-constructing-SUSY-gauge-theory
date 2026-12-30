"""Exact finite Wick sign fixture; no physical kernel or estimate tested."""
from itertools import permutations
from fractions import Fraction
from functools import lru_cache
from math import factorial
from random import Random


def parity(xs):
    return (-1)**sum(xs[i]>xs[j] for i in range(len(xs)) for j in range(i+1,len(xs)))


def wick(c):
    @lru_cache(None)
    def go(word):
        if not word: return {():Fraction(1)}
        i,*tail=word; tail=tuple(tail); ans={}
        def add(k,v): ans[k]=ans.get(k,Fraction())+v
        for op,v in go(tail).items():
            add(tuple(sorted((i,*op))),parity((i,*op))*v)
        for j,b in enumerate(tail):
            for op,v in go(tail[:j]+tail[j+1:]).items():
                add(op,(-1)**j*c[i][b]*v)
        return {k:v for k,v in ans.items() if v}
    return go

rng=Random(8317); fixtures=0
for d in range(6):
  for e in range(4):
    if d+e==0: continue
    n=d+e; L=tuple(range(d)); R=tuple(range(d,n));
    for trial in range(3):
      c=[[Fraction(rng.randint(-7,7),rng.randint(1,3)) for j in range(n)] for i in range(n)]
      # physical intact first block case (arbitrary skew contraction); otherwise off-cap
      if trial==2:
        for i in L:
          for j in L:
            if j>i: c[j][i]=-c[i][j]
      cp=[[((c[i][j]-c[j][i])/2 if (i<d)==(j<d) else c[i][j]) for j in range(n)] for i in range(n)]
      w=wick(c); ans={}; div=factorial(d)*factorial(e)
      for p in permutations(L):
        for q in permutations(R):
          s=parity(p)*parity(q)
          for k,v in w(p+q).items(): ans[k]=ans.get(k,Fraction())+s*v/div
      ans={k:v for k,v in ans.items() if v}
      assert ans==wick(cp)(L+R),(d,e,trial)
      if trial==2:
        # physical first block all anticommutators zero: no first-block averaging needed
        ans2={}
        for q in permutations(R):
          for k,v in w(L+q).items(): ans2[k]=ans2.get(k,Fraction())+parity(q)*v/factorial(e)
        assert {k:v for k,v in ans2.items() if v}==ans
      fixtures+=1
print('PASS exact rational two-block antisymmetric Wick fixtures',fixtures)
