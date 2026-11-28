#!/usr/bin/env python3
"""Independent algebra replay from the original complete plane trace.

All checks are exact. These checks verify the displayed identities, not
the cutoff-uniform analytic limit or a positive-coupling tuning theorem.
"""
import json
from pathlib import Path
import sympy as s

records = []
def record(name, assertions):
    values = [bool(x) for x in assertions]
    assert all(values), (name, values)
    records.append({"name": name, "passed": True, "exact_assertions": len(values)})

I2 = s.eye(2)
Z2 = s.zeros(2)
pauli = [s.Matrix([[0,1],[1,0]]), s.Matrix([[0,-s.I],[s.I,0]]), s.diag(1,-1)]
gamma = [s.diag(1,1,-1,-1)]
for p in pauli:
    gamma.append(Z2.row_join(-s.I*p).col_join((s.I*p).row_join(Z2)))
record("complete_Clifford_frame", [gamma[i]*gamma[j]+gamma[j]*gamma[i] == 2*(i==j)*s.eye(4) for i in range(4) for j in range(4)])

planes = [(a,b) for a in range(4) for b in range(a+1,4)]
sigma, q2G, qGp = s.symbols('sigma q2G qGp', real=True)
Y = (gamma[0]+sigma*s.eye(4))/2
X = s.zeros(6)
for j in [1,2]:
    e, b = planes.index((0,j)), planes.index((j,3))
    X[e,e] = -3*q2G
    X[b,b] = 3*q2G
    X[e,b] = X[b,e] = 3*s.I*qGp
Xzero = s.diag(*[-2 if a==0 else 1 for a,b in planes])

def full_trace(covariance, sink, probe, contraction):
    ans = s.S.Zero
    for ai,(a,b) in enumerate(planes):
        P = gamma[a]*gamma[b]
        if sink == 'T':
            P = gamma[b] if a == 0 else s.zeros(4)
        elif sink == 'S':
            P = P*gamma[0]
        for bi,(c,d) in enumerate(planes):
            if (probe == 'E') != (c == 0):
                continue
            Q = gamma[c]*gamma[d]
            ans -= covariance[ai,bi]*s.trace(contraction*P*Y*Q)
    return s.expand(ans)

expected_nonzero = {
    ('chi','E'): (-12*sigma*q2G,12*q2G),
    ('chi','B'): (12*sigma*q2G,12*q2G),
    ('T','E'): (12*q2G,-12*sigma*q2G),
    ('T','B'): (0,0),
    ('S','E'): (-12*q2G,12*sigma*q2G),
    ('S','B'): (12*q2G,12*sigma*q2G),
}
expected_zero = {
    ('chi','E'): (-12*sigma,12),
    ('chi','B'): (6*sigma,6),
    ('T','E'): (12,-12*sigma),
    ('T','B'): (0,0),
    ('S','E'): (-12,12*sigma),
    ('S','B'): (6,6*sigma),
}
for name,cov,expected in [('all_nonzero_plane_pairs',X,expected_nonzero),('all_harmonic_plane_pairs',Xzero,expected_zero)]:
    assertions=[]
    for (sink,probe),pair in expected.items():
        for contraction,value in zip([s.eye(4),gamma[0]],pair):
            assertions.append(s.simplify(full_trace(cov,sink,probe,contraction)-value)==0)
    record(name,assertions)

m,w1,w2,w3 = s.symbols('m w1 w2 w3',real=True)
w=w1+w2+w3
b=1+m+w
sin2=2*w-w1*w1-w2*w2-w3*w3
diff=s.expand((1+m)*(b*b+1+sin2)-b*((1+m)**2+1))
rhs=((1+m)**2+2*(1+m)-1)*w+2*(1+m)*(w1*w2+w1*w3+w2*w3)
record("entire_Wilson_dispersion", [s.simplify(diff-rhs)==0,
    s.Rational(2591,2592)**2+2*s.Rational(2591,2592)-1==s.Rational(13426561,6718464)])

summ,v=s.symbols('summ v', positive=True)
checks=[]
for sg in [-1,1]:
    c1,c2=-6*sg,18+24*summ
    t1,t2=-v*(12+12*summ),sg*v*(12+12*summ)
    s1,s2=6*v,-sg*v*(18+24*summ)
    delta=s.expand(c1*t2-c2*t1)
    numerator=s.expand(s2*t1-s1*t2)
    checks += [s.factor(delta-v*(12+12*summ)*(12+24*summ))==0,
        s.factor(numerator-sg*v*delta)==0,
        s.factor(s1*c2-s2*c1)==0]
record("independent_full_products_both_mass_signs",checks)

formula=m*(2+m)/(2*(1+m))
record("original_signed_cap_fractions",[
    formula.subs(m,s.Rational(1,2592))==s.Rational(5185,13442112),
    formula.subs(m,-s.Rational(1,2592))==-s.Rational(5183,13431744)])

u,n=s.symbols('u n', positive=True)
p=s.symbols('p',positive=True)
# h = N omega/6. This identity keeps both exact thermal images.
old=72*((u-1/u)/2)*((n-1/n)/2)/(((n**s.Rational(3,2)+n**s.Rational(-3,2))/2)**2)
new=144*((u-1/u)/2)*n**-2*(1-n**-2)/(1+n**-3)**2
record("harmonic_floor_image_identity",[s.simplify(old-new)==0])

out={"reviewer":"ChatGPT, GPT-6 Astra Pro, /root/independent_science",
     "input_commit":"47c86c54fef029f2fd68d024d02c39a605bd7459",
     "grouped_checks":len(records),"exact_assertions":sum(x['exact_assertions'] for x in records),
     "records":records,
     "scope":"Independent exact algebra replay only; no interacting integral or mass tuning."}
target=Path(__file__).with_name('reference_endpoint_review_replay.json')
target.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
