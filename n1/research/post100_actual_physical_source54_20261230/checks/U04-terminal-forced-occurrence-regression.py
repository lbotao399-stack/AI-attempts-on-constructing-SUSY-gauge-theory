#!/usr/bin/env python3
"""Finite signed exterior regression of the actual terminal occurrence evaluator.
Fixtures only: physical coefficients/row estimates supplied separately by primary source.
The direct route expands each original parent choice; the second uses selected
nonempty occurrence IDs and an unmarked complementary forced packing.
"""
from itertools import combinations, product

def subsets(xs):
    xs=tuple(xs)
    return [c for n in range(len(xs)+1) for c in combinations(xs,n)]

def wedge(a,b):
    # canonical full marker+exterior word, ordinary anticommuting signs
    if a & b: return 0,0
    inv=sum(((b & ((1<<i)-1)).bit_count()) for i in range(a.bit_length()) if a>>i&1)
    return (-1 if inv%2 else 1),a|b

def mul(f,g):
    out={}
    for a,x in f.items():
        for b,y in g.items():
            z,c=wedge(a,b)
            if z: out[c]=out.get(c,0)+z*x*y
    return {i:c for i,c in out.items() if c}

def add(f,g):
    out=f.copy()
    for i,x in g.items(): out[i]=out.get(i,0)+x
    return {i:c for i,c in out.items() if c}

def mproduct(fs):
    out={0:1}
    for f in fs: out=mul(out,f)
    return out

def compatible(G,X,D,Bad):
    return (all(D[g] and D[g]==Bad & X[g] for g in G)
            and all(not X[g]&X[h] for g,h in combinations(G,2))
            and set().union(*(D[g] for g in G))==Bad)

def read(f,k):
    labels=(1<<k)-1
    return {i:c for i,c in f.items() if i&labels==labels}

def test():
    # Three forced parents, equal numerical marked occurrences kept distinct.
    # X0 and X1 overlap; X2 disjoint. D flags are exact, not freely chosen.
    X=[{0,1},{1,2},{3}]
    k=3
    # each even combined marker/exterior monomial includes its ordered sign;
    # external coordinate bits ≥k. A/B ordinary occurrence list.
    AB=[(1|8,2),(2|16,-3),(4|32,5),(1|8,2),(3,-1)]
    # K0 genuine marker-free value can vanish; still valid marked alternate.
    K0=[((8|16),1),((16|32),-2),((8|32),3)]
    Km=[[(1|8,-2),(3,3)],[(2|16,4),(4|32,1)],[(4|32,-1),(1|8,2)]]
    checks=0
    for bits in range(16):
      Bad={j for j in range(4) if bits>>j&1}
      D=[Bad&ex for ex in X]
      for vals in product((0,1,-1),repeat=3):
        # direct: expand actual one-parent alternatives, then multiply forced packing
        directK={}
        for G in subsets(range(3)):
          if compatible(G,X,D,Bad):
            rows=[]
            for g in G:
              a={K0[g][0]:vals[g]*K0[g][1]} if vals[g] else {}
              for m,c in Km[g]: a=add(a,{m:c})
              rows.append(a)
            directK=add(directK,mproduct(rows))
        direct=read(mul(mproduct([{0:1,m:c} for m,c in AB]),directK),k)
        # secondary: exact marked occurrence IDs, then unmarked forced complement
        occurrences=[(None,m,c) for m,c in AB]+[(g,m,c) for g,row in enumerate(Km) for m,c in row]
        answer={}
        for T in subsets(range(len(occurrences))):
          chosen=[occurrences[j] for j in T]
          parents=[g for g,_,_ in chosen if g is not None]
          if len(set(parents))!=len(parents): continue
          labels=[m&((1<<k)-1) for _,m,_ in chosen]
          if (sum(l.bit_count() for l in labels)!=k or
              any(l&e for l,e in combinations(labels,2))):continue
          for U in subsets(range(3)):
            if set(U)&set(parents):continue
            if compatible(tuple(parents)+U,X,D,Bad):
              f=mproduct([{m:c} for _,m,c in chosen]+[
                {K0[g][0]:vals[g]*K0[g][1]} if vals[g] else {} for g in U])
              answer=add(answer,read(f,k))
        assert direct==answer,(Bad,vals,direct,answer)
        checks+=1
    print('PASS',checks,'exact signed exterior terminal occurrence regressions')
if __name__=='__main__': test()
