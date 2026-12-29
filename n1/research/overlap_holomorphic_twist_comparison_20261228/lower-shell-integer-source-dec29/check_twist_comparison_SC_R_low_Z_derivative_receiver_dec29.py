#!/usr/bin/env python3
from pathlib import Path
from hashlib import sha256
SRC=Path(__file__).with_name('check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py').read_bytes()
assert sha256(SRC).hexdigest()=='5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8'
txt=SRC.decode()
exec(txt[:txt.index('Y0=mul(B,S)')])
xx=(1,0);yy=(0,1);uu=(2,0);zz=(1,1);vv=(0,2)
Z111=dot(xx,uu)
Z112=sc(add(dot(yy,uu),sc(dot(xx,zz),2)),F(1,3))
Z122=sc(add(dot(xx,vv),sc(dot(yy,zz),2)),F(1,3))
Z222=dot(yy,vv)
R0=add(dA(Z111,(0,3)),sc(dA(Z112,(1,2)),-3),sc(dA(Z122,(2,1)),3),sc(dA(Z222,(3,0)),-1))
assert R0==sc(r,2)
assert delta(R0)==sc(dr,2)
assert delta(R0)==add(dA(delta(Z111),(0,3)),sc(dA(delta(Z112),(1,2)),-3),sc(dA(delta(Z122),(2,1)),3),sc(dA(delta(Z222),(3,0)),-1))
print('PASS actual low receiver candidate: R = (p2^3 Z111-3p1 p2² Z112+3p1² p2 Z122-p1³ Z222)/2; delta commutes, deltaR nonzero')
# Free Spin4 character multiplicities: twice-spin tuple (l,r), chirality charge.
def tensor(a,b):
 return [(l,r) for l in range(abs(a[0]-b[0]),a[0]+b[0]+1,2)
               for r in range(abs(a[1]-b[1]),a[1]+b[1]+1,2)]
Fg=[(2,0),(0,2)]; dFg=[(3,1),(1,3)]
W=[((1,0),-1),((0,1),1)]; dW=[((2,1),-1),((1,2),1)]
# Dimension 7/2 odd F*lambda; dimension 9/2 derivative F*lambda, F*derivative lambda plus 3 spin.
typeC=(0,3)
lower=[(t,q) for f in Fg for w,q in W for t in tensor(f,w) if t==typeC and q%4==3]
top=[(t,q) for f in dFg for w,q in W for t in tensor(f,w) if t==typeC and q%4==3]
top +=[(t,q) for f in Fg for w,q in dW for t in tensor(f,w) if t==typeC and q%4==3]
# SU2 color epsilon, three odd slots => symmetric powers in each Weyl species.
for t,q in [((3,0),-3),((2,1),-1),((1,2),1),((0,3),3)]:
 if t==typeC and q%4==3:top.append((t,q))
assert lower==[] and sorted(top)==[((0,3),-1),((0,3),3)]
print('PASS free C type (left0,right3/2), w≤9/2, residual charge−1: only correct integer−1 and wrong integer+3 top lines')
