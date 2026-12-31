#!/usr/bin/env python3
"""Exact finite Wick pairing, no same-slot contractions, independent
crossing-sign and external-polarization determinant/permanent checks."""
from itertools import combinations,permutations
from random import Random
import sympy as s
rng=Random(310)
# Each case slots contiguous; random parity composition, both odd/even.
def matchings(l,slots,odd):
    if not l:
        yield (); return
    a,*rest=l
    for i,b in enumerate(rest):
        if slots[a]!=slots[b] and odd[a]==odd[b]:
            for M in matchings(rest[:i]+rest[i+1:],slots,odd):
                yield ((a,b),)+M
def crossing(M,odd):
    O=[tuple(sorted(p)) for p in M if odd[p[0]]]
    n=sum((a<c<b<d) or (c<a<d<b) for (a,b),(c,d) in combinations(O,2))
    return (-1)**n
def recursion(l,slots,odd,K):
    if not l:return 1
    a,*rest=l
    out=0
    for i,b in enumerate(rest):
        if slots[a]!=slots[b] and odd[a]==odd[b]:
            sign=(-1)**sum(odd[c] for c in rest[:i]) if odd[a] else 1
            out+=sign*K[a,b]*recursion(rest[:i]+rest[i+1:],slots,odd,K)
    return out
def direct(M,odd,K):
    z=crossing(M,odd)
    for a,b in M:z*=K[a,b]
    return z
def permanent(A):
    if not A:return 1
    return sum(s.prod(A[i][j] for i,j in enumerate(p))
               for p in permutations(range(len(A))))
def fixed_slot_polarization(l,j,slots,odd,K):
    inside=[a for a in l if slots[a]==j]; outside=[a for a in l if slots[a]!=j]
    inside_e=[a for a in inside if not odd[a]]; inside_o=[a for a in inside if odd[a]]
    outside_e=[a for a in outside if not odd[a]]; outside_o=[a for a in outside if odd[a]]
    if len(inside_e)>len(outside_e) or len(inside_o)>len(outside_o):return 0
    total=0
    for E in combinations(outside_e,len(inside_e)):
      for O in combinations(outside_o,len(inside_o)):
        rem=[a for a in outside if a not in E+O]
        base=list(zip(inside_e,E))+list(zip(inside_o,O))
        # Rewrite odd cross-slot pairs in slot-first field order.
        # Its orientation factor is independent of the permutation of mates.
        orient=(-1)**sum(b<a for a,b in zip(inside_o,O))
        for M0 in matchings(rem,slots,odd):
          M=tuple(tuple(sorted(p)) for p in base)+M0
          sign=crossing(M,odd)*orient
          q=s.prod(K[a,b] for a,b in M0)
          p=permanent([[K[a,b] for b in E] for a in inside_e])
          d=s.Matrix([[K[a,b] for b in O] for a in inside_o]).det() if O else 1
          total+=sign*q*p*d
    return total
cases=0
for roster in [(2,2),(2,2,2),(3,3,2),(1,3,2,2),(4,2,2),(2,2,2,2)]:
 n=sum(roster); slots=sum(([i]*a for i,a in enumerate(roster)),[])
 for trial in range(30):
  odd=[rng.randrange(2) for _ in range(n)]
  K={}
  for a,b in combinations(range(n),2):
   K[a,b]=rng.randint(-3,3)
   K[b,a]=-K[a,b] if odd[a] and odd[b] else K[a,b]
  l=list(range(n)); a=recursion(l,slots,odd,K)
  assert a==sum(direct(M,odd,K) for M in matchings(l,slots,odd))
  for j in range(len(roster)):
   assert a==fixed_slot_polarization(l,j,slots,odd,K),(roster,trial,j,a)
  cases+=1
print('PASS',cases,'exact mixed-parity Wick cases: recursive sign equals global odd crossing sign; every fixed-slot complement decomposition equals signed permanent×determinant.')
