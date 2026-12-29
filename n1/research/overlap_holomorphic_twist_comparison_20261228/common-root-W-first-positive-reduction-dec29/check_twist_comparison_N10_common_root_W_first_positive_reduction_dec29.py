#!/usr/bin/env python3
from pathlib import Path
from hashlib import sha256
source=Path(__file__).with_name('check_twist_comparison_N10_formal_Massey_first_homotopy_reduction_dec29.py').read_bytes()
assert sha256(source).hexdigest()=='a699bbad01c420fcb09ead1e21937cab2f3b4f0b7c85f7954040d814598a39eb'
# Upstream exec inherits __file__, both source parents are beside new checker.
exec(source.decode())
# The free two-mark common-root only contracts the two marked fields.
assert not hnorm(S,Z)
assert not hnorm(S,mul(S,S))
# First-positive common-root product difference exactly has no b-c cross between S and Z.
diff=add(m1pure(S,mul(Z,B)),mul(S,m1pure(Z,B)),
         sc(m1pure(Z,mul(S,B)),-1),sc(mul(Z,m1pure(S,B)),-1))
print('common-root direct m1 diff size',len(diff),flush=True)
# Even if formal product representation differs by exact, verify actual Cartan component vanishes.
assert not cartan(diff)
# The reduced W expression needs no direct binary coefficients once exact common-root homotopy is invoked.
w_alt=add(mul(S,hassoc(B)),sc(hassoc(Y0),-1),
          sc(mul(S,Vprim0),2),sc(mul(Z,K0),-2))
X_axis=mono(e=((0,0,0),),o=((1,0,0),(0,1,0),(2,0,0),(1,1,0),(0,2,0)))
xk=next(iter(X_axis))
assert cartan(w_alt)==sc(X_axis,F(15,4))
print('W_alt axis',cartan(w_alt).get(xk,0)/X_axis[xk],flush=True)
assert not delta(w_alt)
assert not delta(add(w_alt,sc(Wh,-1)))
assert not add(delta(dpre(invbasis(1,4,8),add(w_alt,sc(Wh,-1)))),sc(add(w_alt,sc(Wh,-1)),-1))
print('PASS direct common-root m1 removal; same 15/4 X0 class',flush=True)
