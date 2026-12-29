#!/usr/bin/env python3
from pathlib import Path
from hashlib import sha256
s=Path(__file__).with_name('check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py').read_bytes()
assert sha256(s).hexdigest()=='5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8'
exec(s.decode().split('from functools import lru_cache')[0])
def deriv(P,i):
 arr=[]
 for(e,o),v in P.items():
  for k,t in enumerate(e):
   a=list(t);a[i]+=1;arr.append(mono(e[:k]+(tuple(a),)+e[k+1:],o,v))
  for k,t in enumerate(o):
   a=list(t);a[i]+=1;arr.append(mono(e,o[:k]+(tuple(a),)+o[k+1:],v))
 return add(*arr)
assert q1(B)==sc(C,-2)
for i,t in enumerate((x,y)):assert q1(dot(t,zero,True))==sc(deriv(S,i),-1)
assert not q1(S)
print('PASS pinned formal q1 B=-2C, J_i=-p_i S, S=0')
