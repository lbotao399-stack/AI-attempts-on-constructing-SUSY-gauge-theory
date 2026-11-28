"""Exact cubature-class null: why completed 7-node tier cannot sign full q."""
from pathlib import Path
from hashlib import sha256
s=Path('fifth-spin2-outer-q28-tier3-reference.py').read_text()
exec(compile(s[:s.index("assert folded_x.a")],'q28-reference','exec'),globals())
axis0=z(F(24)+40*F(j['b0']))/t;alpha1=z(F(8000,641))/t
sq=folded_x**2
res=[]
for g in j['groups']:
 vals=[]
 for row in g['rows']:
  q0,_,qp,_=map(ivq,row['q_exact']);x=axis0*q0+alpha1*qp
  vals.append(ivq(row['weight_exact'])*qp*(x**2-sq))
 res.append(sum(vals))
n=sum(res)
assert n.b<0 and res[-1].a<=0<=res[-1].b
print(json.dumps(dict(status='CUBATURE_ENVELOPE_NULL_NOT_ACTUAL_SOURCE_COMPONENT',
 coefficient='q_parallel*(x^2-x_tier3^2)',full_true_positive_reference_integral_display=[float(n.a),float(n.b)],
 zero_on_all_7_measured_q_nodes=True,only_P_q_polynomial_non_inference=True)))
