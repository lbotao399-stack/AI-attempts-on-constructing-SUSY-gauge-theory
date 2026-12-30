"""Exact independent Fock-space verification of the Ward W4 double contraction.
Finite algebra only; not the actual interacting amplitude.
"""
from fractions import Fraction as F
from random import Random

def apply_one(state,p,h):
    if not(state>>h&1): return None
    sign=(-1)**((state&((1<<h)-1)).bit_count())
    state^=1<<h
    if state>>p&1: return None
    sign*=(-1)**((state&((1<<p)-1)).bit_count())
    return state|1<<p,sign

def op(A,v):
    out={}
    for s,c in v.items():
      for p,row in enumerate(A):
       for h,a in enumerate(row):
        if a:
         t=apply_one(s,p,h)
         if t: out[t[0]]=out.get(t[0],F(0))+c*a*t[1]
    return {s:c for s,c in out.items() if c}

def lin(*terms):
    out={}
    for fac,v in terms:
     for s,c in v.items():out[s]=out.get(s,F(0))+fac*c
    return {s:c for s,c in out.items() if c}
def mm(A,B):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)]for r in A]
def traceH(A,h):return sum(A[i][i] for i in range(h))
def fixture(n,h,seed):
 r=Random(seed);v={(1<<h)-1:F(1)}
 C=[[F(r.randint(-3,3)) if i>=h and j<h else F(0) for j in range(n)]for i in range(n)]
 B=[[F(r.randint(-3,3)) if i<h and j>=h else F(0) for j in range(n)]for i in range(n)]
 # Positive exterior graph creation operator dΓ(C), deexcitation dΓ(B).
 lhs=lin((F(1,2),op(B,op(C,op(C,v))))); term1=op(C,v);term2=op(mm(mm(C,B),C),v)
 rhs=lin((traceH(mm(B,C),h),term1),(-1,term2))
 assert lhs==rhs
 bad=lin((traceH(mm(B,C),h),term1),(1,term2))
 return int(lhs!=bad)

if __name__=="__main__":
 tests=[fixture(n,h,s) for n,h in [(4,2),(6,3),(7,3)] for s in range(30)]
 assert sum(tests)>80
 print("PASS",len(tests),"exact Fock identities;",sum(tests),"nonzero sign mutations rejected")

