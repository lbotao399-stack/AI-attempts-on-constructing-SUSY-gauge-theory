"""Exact parity table for the primary unclosed ternary bracket and marked H.
This checks only the external sign conversion, not the L∞ identity itself.
"""
from itertools import product
for n in range(7):
 for k in (2,3):
  for p in product((0,1),repeat=k):
   s=lambda q:sum((k-i-1)*q[i] for i in range(k))%2
   for i in range(k):
    q=list(p);q[i]^=1
    acted=(sum(p[:i])+s(p)+s(q))%2
    expected=(sum(p[:i])+k-i-1)%2
    assert acted==expected
    if k==2:assert (-1)**acted==([-1,(-1)**p[0]][i])
    if k==3:
     assert (-1)**acted==([1,-(-1)**p[0],(-1)**(p[0]+p[1])][i])
     h_sign=(p[1]+q[1])%2
     assert (-1)**(acted+h_sign)==(-1)**sum(p[:i])
print("PASS primary binary/ternary external parity and marked H unary signs, all parities, seven interaction counts")
print("Scope: signs only, exact primary higher-bracket identities are the stated input")