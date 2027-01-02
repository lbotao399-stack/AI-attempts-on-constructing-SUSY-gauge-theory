"""Exact Fock raw pair restoration and mod-four projection, including rank jumps."""
from itertools import product
from fractions import Fraction as F
D=8
def add(a,b,sign=1):
    out=dict(a)
    for k,v in b.items(): out[k]=out.get(k,0)+sign*v
    return {k:v for k,v in out.items() if v}
def op(v,i,create):
    out={}
    for m,x in v.items():
        if bool(m&(1<<i))==create: continue
        y=m^(1<<i)
        z=(-1)**((m&((1<<i)-1)).bit_count())
        out[y]=out.get(y,0)+z*x
    return {k:v for k,v in out.items() if v}
def L(v,i):
    return add(op(v,i,False),op(v,i^1,True),1 if i%2==0 else -1)
def apply(v,p,q):
    for a,(x,y) in enumerate(zip(p,q)):
      if y!=x: v=add(v,L(L(v,2*a+1),2*a),y-x)
    return v
def mask(p): return sum(3<<(2*i) for i,b in enumerate(p) if b)
pairs=list(product(range(2),repeat=D//2))
checks=0; jump=0; incompatible=0
for p,q in product(pairs,repeat=2):
    mp,mq=mask(p),mask(q)
    v={mp:1}
    out=apply(v,p,q)
    assert out=={mq:1}
    # Matrix projection onto charge zero on this honest input column.
    proj={m:x for m,x in out.items() if (m.bit_count()-mp.bit_count())%4==0}
    if (mp.bit_count()-mq.bit_count())%4:
      assert proj=={} and proj!=out
      incompatible+=1
      continue
    assert proj==out
    if mp.bit_count()!=mq.bit_count(): jump+=1
    for word in ([],[0],[1],[0,1],[2,4,1],[3,3],[7,2,0,6]):
      a=proj; b=out
      for j in reversed(word): a=L(a,j); b=L(b,j)
      assert a==b
      checks+=1
print(f'{checks} exact whole-owner projected raw-word checks; {jump} nonzero compatible rank changes, {incompatible} incompatible rank witnesses PASS')
