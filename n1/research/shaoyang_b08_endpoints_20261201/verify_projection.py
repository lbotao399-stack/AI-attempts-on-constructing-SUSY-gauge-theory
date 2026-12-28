#!/usr/bin/env python3
"""Exact identities on original complete-column variables; no toy spectral model."""
import json
import sympy as s
G,H,d,c1,c2,a,z,M,m,p,D=s.symbols('G H d c1 c2 a z M m p D', real=True)
K=G*H-d*d
W=c2*G+c1*d
q=s.Matrix([d,-G]); v=s.Matrix([c2,c1]); gram=s.Matrix([[G,d],[d,H]])
inner=lambda u,v:(u.T*gram*v)[0]
zero=lambda x: s.factor(x)==0
assert zero(inner(s.Matrix([1,0]),q))
assert zero(inner(q,q)-G*K)
assert zero(inner(v,v)-(W*W+c1*c1*K)/G)
assert zero(inner(v,q)+c1*K)
# <b,x>=a, <b,y>=z+d*a/G, no source column omitted.
p_actual=s.expand(d*a-G*(z+d*a/G))
D_actual=s.expand(W-c2*a-c1*(z+d*a/G))
assert zero(p_actual+G*z)
assert zero(D_actual-(W*(1-a/G)-c1*z))
assert zero(inner(q+m*v,q+m*v)-(G*K-2*m*c1*K+m*m*inner(v,v)))
r=s.expand(p_actual-m*D_actual)
assert zero(r-(d*a-G*(z+d*a/G)+m*(c2*a+c1*(z+d*a/G))-m*W))
# Projection norm with coefficient of orthogonal y fixed to z/(K/G).
bproj=s.Matrix([a/G-d*z/K,G*z/K])
assert zero(inner(bproj,bproj)-(a*a/G+G*z*z/K))
assert zero((a*a/G+G*z*z/K).subs(z,-p/G)-(a*a/G+p*p/(G*K)))
# Same actual p,D ellipse, retaining their covariance.
a_from=s.solve(D-(W*(1-a/G)+c1*p/G),a)[0]
assert zero(a_from-(G*(W-D)+c1*p)/W)
# Explicit 6-plane, 2x2 Hilbert--Schmidt neighborhood constant.
assert 6*2*4**2==192
print(json.dumps({'status':'pass','symbolic_identities':11,'neighborhood_constant':192,
 'actual_haar_integral_evaluated':False,'endpoint_sign_proved':False,
 'scope':'complete original column identities; analytic positive-measure proof is separate'},indent=2))
