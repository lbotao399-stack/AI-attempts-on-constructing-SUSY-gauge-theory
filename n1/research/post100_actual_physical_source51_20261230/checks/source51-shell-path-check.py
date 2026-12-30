"""Exact combinatorial check of the 4D cubical shell path homotopy."""
from itertools import product
def shell(v,R): return R<=max(map(abs,v))<=2*R
def walk(v,moves):
    v=list(v)
    for i in moves:
        v[i]+=1
        yield tuple(v)
def witness(v,R): return [i for i,x in enumerate(v) if abs(x)>=R]
def path(v,k,R):
    order=[i for i in range(4) if i!=k]+[k]
    return [i for i in order for _ in range(2*R-v[i])]
def valid(v,m,R):
    pts=list(walk(v,m))
    assert shell(v,R) and all(shell(x,R) for x in pts)
    assert (pts[-1] if pts else v)==(2*R,)*4
def swap_to(v,current,target,R):
    seq=list(current); num=0
    # All moves positive. A swap is accepted only if alternate intermediate vertex is in shell.
    for pos,axis in enumerate(target):
        j=seq.index(axis,pos)
        while j>pos:
            a,b=seq[j-1:j+1]
            assert a!=b
            base=list(v)
            for c in seq[:j-1]: base[c]+=1
            one=base[:];one[a]+=1
            two=base[:];two[b]+=1
            end=one[:];end[b]+=1
            assert all(shell(t,R) for t in (base,one,two,end))
            seq[j-1],seq[j]=b,a
            j-=1;num+=1
    assert seq==target
    return num
def witness_change(v,i,j,R):
    if i==j:return 0
    l=next(k for k in range(4) if k not in [i,j])
    p=path(v,i,R); q=path(v,j,R)
    mid1=[l]*(2*R-v[l])+[x for x in p if x!=l]
    mid2=[l]*(2*R-v[l])+[x for x in q if x!=l]
    return swap_to(v,p,mid1,R)+swap_to(v,mid1,mid2,R)+swap_to(v,q,mid2,R)
vs=es=wc=swaps=0; maximum=0
for R in [1,2,3]:
  for v in product(range(-2*R,2*R+1),repeat=4):
    if not shell(v,R):continue
    vs+=1; W=witness(v,R);i=W[0];valid(v,path(v,i,R),R)
    for j in W:
      wc+=1; n=witness_change(v,i,j,R);swaps+=n;maximum=max(maximum,n)
    for axis in range(4):
      z=list(v);z[axis]+=1;z=tuple(z)
      if not shell(z,R):continue
      es+=1; W2=witness(z,R);j=W2[0]; k=next(iter(set(W).intersection(W2)))
      # Compare framed endpoint paths to same witness, then commute edge through path.
      n=witness_change(v,i,k,R)+witness_change(z,j,k,R)+swap_to(v,[axis]+path(z,k,R),path(v,k,R),R)
      swaps+=n;maximum=max(maximum,n)
      assert n<=C*R*R if (C:=1000) else False
print(f"PASS exact 4D shell swaps: {vs} vertices, {es} positive edges, {wc} witness comparisons, {swaps} literal plaquette swaps; max {maximum}")
