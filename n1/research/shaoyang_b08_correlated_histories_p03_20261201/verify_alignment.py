"""Exact Haar controls for complex alignment and original Casimir constants.

These finite polynomial checks are not an evaluation of the interacting
Wilson law. General graph, measure, and source-degree assertions are in
the analytic proof with the original source files pinned separately.
"""
import json
import sympy as s

x=s.symbols("x0:4",real=True)


def X(a,f):
    out=-x[a]*s.diff(f,x[0])/2
    for b in range(1,4):
        v=(x[0] if a==b else 0)-sum(s.LeviCivita(a,b,c)*x[c] for c in range(1,4))
        out+=v*s.diff(f,x[b])/2
    return s.expand(out)


def E(f):
    result=0
    for powers,coeff in s.Poly(s.expand(f),*x).terms():
        if any(k%2 for k in powers):
            continue
        half=[k//2 for k in powers]
        moment=s.prod(s.rf(s.Rational(1,2),k) for k in half)/s.rf(2,sum(half))
        result+=coeff*moment
    return s.simplify(result)


def D_pair(a,b):
    return s.simplify(sum(E(s.conjugate(X(k,u))*X(k,v))
                         for u,v in zip(a,b) for k in range(1,4)))


def covariance(f,g):
    return s.simplify(E(f*g)-E(f)*E(g))


def correction(a,b):
    return s.simplify(covariance(a[0],b[1])-covariance(a[1],b[0]))


# Original T_a=-i sigma_a/2 gives the 3/4 and degree-six 12 Casimirs.
for degree,eigenvalue in [(1,s.Rational(3,4)),(6,s.Integer(12))]:
    harmonic=(x[0]+s.I*x[1])**degree
    assert s.expand(sum(X(k,X(k,harmonic)) for k in range(1,4))+eigenvalue*harmonic)==0
assert E(x[0]**2)==s.Rational(1,4)
assert s.simplify(D_pair([x[0]],[x[0]])-s.Rational(3,4)*E(x[0]**2))==0

# Complete complex two-vectors with a nonzero misalignment.
a=[x[0]+s.I*x[1],x[2]+x[0]*x[3]]
b=[(1+2*s.I)*a[0]+x[1]*x[2]+s.I*x[2],
   (1+2*s.I)*a[1]+x[0]**2-x[3]**2+x[0]]
da=D_pair(a,a)
db=D_pair(b,b)
hab=D_pair(a,b)
lam=s.simplify(hab/da)
shift=[s.expand(v-lam*u) for u,v in zip(a,b)]
gram=s.simplify(da*db-s.conjugate(hab)*hab)
assert da>0 and gram>0
assert s.simplify(da*D_pair(shift,shift)-gram)==0
assert correction(a,shift)==correction(a,b)
cv=correction(a,b)
assert s.simplify(s.Rational(16,9)*gram-s.conjugate(cv)*cv)>=0

# Exact alignment must give zero without a triangle-inequality loss.
aligned=[(s.Rational(7,5)+s.I*s.Rational(3,2))*v for v in a]
assert correction(a,aligned)==0
ha=D_pair(a,aligned)
assert s.simplify(da*D_pair(aligned,aligned)-s.conjugate(ha)*ha)==0

# Forbidden nonconstant lambda: pointwise parallel does not cancel covariance.
aa=[s.Integer(1),x[0]]
bb=[x[0],x[0]**2]
assert s.expand(aa[0]*bb[1]-aa[1]*bb[0])==0
assert correction(aa,bb)==-s.Rational(1,4)

print(json.dumps({
    "status":"PASS",
    "scope":"exact finite Haar polynomial controls; no interacting gauge integral",
    "groups":["original_SU2_Casimirs_and_Haar_normalization",
              "complex_Dirichlet_alignment_and_variable_lambda_negative_control"],
    "degree_six_Casimir":12,
    "Dirichlet_gram":str(gram),
    "complex_fixture_covariance":str(cv),
    "variable_lambda_covariance":"-1/4",
    "gpu":False,
    "repository_writes":0
},indent=2))
