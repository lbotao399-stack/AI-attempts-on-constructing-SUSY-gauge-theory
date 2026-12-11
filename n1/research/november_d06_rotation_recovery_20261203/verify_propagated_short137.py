#!/usr/bin/env python3
"""Finite original-character center marks, cyclic split, locality/clock budgets. No simulated Wilson distribution."""
from fractions import Fraction as F
from math import factorial
from collections import Counter,defaultdict
from pathlib import Path
from hashlib import sha1
from itertools import product
import sympy as S

here=Path(__file__).resolve().parent
scope='n1/research/november_d06_rotation_recovery_20261203'
pins={'haar_ball_wilson_graphs.md':('d06_haar_balls_r74','be4e1b97b58210697fd03a5f1034b26dd486e17d'),
      'physical_tangent135.md':('r135_research','5ce06f93e14920da28523e5bf823a72d3ac6d4fa'),
      'electric_fsum_lead113.md':('r113_research','1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b'),
      'charged_gram136.md':('r136_research','e6219c249cee8ee7da9c8d82ed39b19a4d770c14'),
      'ward127.md':('r127_research','b2632951aa62365ef79267b0f9095ae3464ac8be'),
      'haar_adjoint137.md':('r137_research','ea0670ef6363301d62c3a91a702c910cb1134296')}
for f,(d,h) in pins.items():
    def valid(q):
        if not q.is_file():return False
        b=q.read_bytes()
        return sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()==h
    assert any(valid(q) for q in [here/f,here.parent/d/f,here.parents[2]/scope/f]),f
cnt=Counter()
# c^n=2^-n (chi_1/2)^n; coefficients by the true SU(2) tensor rule.
chars=[{0:F(1)}]
for n in range(1,35):
    row=defaultdict(F)
    for l,w in chars[-1].items():
        row[l+1]+=w/2
        if l:row[l-1]+=w/2
    chars.append(row)
for n in range(35):
    for l in range(n+1):
        cb=chars[n].get(l,F(0))
        prev=chars[n-2].get(l,F(0)) if n>=2 else F(0)
        eig=F(l*(l+2),4)
        # R applied in *each original representation* = exact
        # coefficient in k0 times its marked one-plaquette ratio.
        assert eig*cb==F(3*n,4)*cb+F(n*(n-1),4)*(cb-prev)
        cnt['original SU2 Wilson center-kernel character coefficients']+=1

# Distinct two-cut and true intermediate central mark: arbitrary
# noncommuting site multipliers and positive transfer sandwich; trace
# expansion is independent of the choice of remote cut.
for n,t in [(12,2),(14,3),(16,4),(18,5)]:
    for s in [1,2,3]:
        k=S.diag(S.Rational(2,3),S.Rational(3,5)); K=k*k
        C=S.Matrix([[3,s],[s,5]]); X=k*C*k
        O=S.diag(-s,2*s); B=S.diag(1,4)
        T=(X**(n-2*t)*O.T*X**t*B*X**t*O).trace()
        factors=[]
        for u in range(n):
            mark=O if u==0 or u==2*t else B if u==t else S.eye(2)
            factors.append(C*k*mark*k)
        prod=S.eye(2)
        for x in factors:prod=prod*x
        assert T==prod.trace()
        # Replacing by scalar product of independent middle expectations
        # is NOT a true trace identity for this correlated example.
        alone=(X**n*B).trace()/((X**n).trace())
        assert T!=(X**(n-2*t)*O.T*X**(2*t)*O).trace()*alone
        cnt['cyclic midpoint placements and false factorization guards']+=1

# Finite discrete cost constraints using actual original beta=4 log N
# in logarithmic coordinates. Root and index rounding costs at most 1.
for b,lost,desired in product([10,15,30,60],[0,2,4],[1,3,9]):
    c=F(1,11);K=11*(lost+desired+1)
    t=K*b**6
    assert -c*F(t,b**5)+lost*b<=-desired*b
    for e in [1,2,3]:
        assert F(e*t,b**5)>=K*b
    cnt['sixth-power open-arc price guards']+=1
print('PASS;',len(pins),'genuine source pins;',dict(cnt))
