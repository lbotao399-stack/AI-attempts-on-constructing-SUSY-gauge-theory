#!/usr/bin/env python3
"""Exact algebra checks only; no original gauge integral or endpoint sign."""
from fractions import Fraction as F
from itertools import product
import json

class P(dict):
    def __add__(self, other):
        other = other if isinstance(other, P) else P({(): F(other)})
        out = P(self)
        for m, c in other.items():
            out[m] = out.get(m, F(0)) + c
            if not out[m]:
                del out[m]
        return out
    __radd__ = __add__
    def __neg__(self):
        return P({m: -c for m, c in self.items()})
    def __sub__(self, other):
        return self + -(other if isinstance(other, P) else P({(): F(other)}))
    def __rsub__(self, other):
        return -self + other
    def __mul__(self, other):
        other = other if isinstance(other, P) else P({(): F(other)})
        out = P()
        for m, a in self.items():
            for n, b in other.items():
                key = tuple(sorted(m+n))
                out[key] = out.get(key, F(0)) + a*b
        return P({m: a for m, a in out.items() if a})
    __rmul__ = __mul__

def v(name):
    return P({(name,): F(1)})

def eq(a, b):
    assert not a-b, (a, b)

def mm(a, b):
    return [[sum(a[i][k]*b[k][j] for k in range(4))
             for j in range(4)] for i in range(4)]

def tr(a):
    return sum(a[i][i] for i in range(4))

def constants(R, r, h):
    R, r, h = F(R), F(r), F(h)
    assert R > 1 and 0 <= r < 1 and h >= 0
    J = R/(1+R)-r/(1+r)
    D = R/(1+R)-r/(1-r)
    K = R/(R-1)+r/(1-r)
    return J-(2*h+h*h)*K, D-h*K, J, D, K

def main():
    g0 = [[(1 if i < 2 else -1) if i == j else 0
           for j in range(4)] for i in range(4)]
    charge = [[0,0,0,1], [0,0,-1,0], [0,1,0,0], [-1,0,0,0]]
    q2 = mm(charge, g0)
    readout_checks = 0
    for i, j in product(range(4), repeat=2):
        H = [[int((a,b)==(i,j)) for b in range(4)] for a in range(4)]
        assert tr(mm(charge, mm(g0,H))) == tr(mm(q2,H))
        assert tr(mm(q2, mm(g0,H))) == tr(mm(charge,H))
        readout_checks += 2

    e1,e2,b1,b2 = [v(x) for x in ("e1","e2","b1","b2")]
    eq((b1-e1)*e2-(b2-e2)*e1, b1*e2-b2*e1)

    ap,am,up,um,vp,vm = [v(x) for x in ("ap","am","up","um","vp","vm")]
    d1,d2 = -up+um, -up-um
    t1,t2 = -vp-vm, -vp+vm
    s1,s2 = d2-2*t1, d1-2*t2
    physical_p = s2*t1-s1*t2
    eq(physical_p, 2*(up*vm-um*vp))
    eq((ap-am)*t2-(ap+am)*t1, 2*(ap*vm+am*vp))
    assert not physical_p.get(tuple(sorted(("up","vp"))), 0)
    assert not physical_p.get(tuple(sorted(("um","vm"))), 0)
    wrong_same_spin = physical_p + 2*up*vp
    assert wrong_same_spin != physical_p

    Ap,Bp,Cp,Am,Bm,Cm = [v(x) for x in ("Ap","Bp","Cp","Am","Bm","Cm")]
    gram_wedge = (Ap+2*Cp+Bp)*(Am+Cm)-(Am+2*Cm+Bm)*(Ap+Cp)
    retained = Bp*Am-Bm*Ap+Cp*(Am-Bm)+Cm*(Bp-Ap)
    eq(gram_wedge, retained)
    assert gram_wedge != Bp*Am-Bm*Ap

    x,y,u,z = [v(q) for q in ("x","y","u","z")]
    # x=sqrt(A-), y=sqrt(B-), u=sqrt(B+), z=sqrt(A+).
    lower = u*u*x*x-y*y*z*z-z*u*(x*x-y*y)-x*y*(u*u-z*z)
    eq(lower, (u-z)*(x-y)*(u*x-z*y))

    R,r,h = F(2),F(1,4),F(1,20)
    CP,CD,J,D,K = constants(R,r,h)
    assert (CP,CD,J,D,K)==(F(91,400),F(13,60),F(7,15),F(1,3),F(7,3))
    assert 2*CP == F(91,200) and 2*CD == F(13,30)
    mass=F(1,2592)
    q=1/(1+mass)
    s=(1/q-q)/2
    assert s == F(5185,2*2592*2593)
    eta=h*s
    kp,km = r/(1-r), R/(R-1)

    correlations=[F(-1),F(-3,4),F(-1,2),F(0),F(1,2),F(3,4),F(1)]
    norm_cases=[(1,4,2,1),(1,8,3,1),(2,16,8,2),(1,5,4,1)]
    gram_cases=0
    error_box_cases=0
    for ep,bp,em,bm in norm_cases:
        for cp,cm in product(correlations, repeat=2):
            Aplus,Bplus=F(ep*ep),F(bp*bp)
            Aminus,Bminus=F(em*em),F(bm*bm)
            Cplus,Cminus=cp*ep*bp,cm*em*bm
            aplus=Aplus+2*Cplus+Bplus
            aminus=Aminus+2*Cminus+Bminus
            qplus=Aplus+Cplus
            qminus=Aminus+Cminus
            assert aplus>0 and aminus>0
            alphap,alpham=qplus/aplus,qminus/aminus
            assert -r/(1-r)<=alphap<=r/(1+r)
            assert R/(R+1)<=alpham<=R/(R-1)
            assert Aplus<=kp*kp*aplus
            assert Aminus<=km*km*aminus
            wedge=aplus*qminus-aminus*qplus
            lower_factor=F((bp-ep)*(em-bm)*(bp*em-ep*bm))
            assert wedge>=lower_factor>0
            gram_cases+=1
            # Larger scalar error box encloses the actual frequency-form errors.
            # Its vertices are algebra diagnostics, not physical transition data.
            for eu,fu,ev,fv in product((-1,1), repeat=4):
                uplus=aplus*(s+eu*eta)
                uminus=aminus*(s+fu*eta)
                vplus=aplus*(s*alphap+ev*eta*kp)
                vminus=aminus*(s*alpham+fv*eta*km)
                p=2*(uplus*vminus-uminus*vplus)
                determinant=2*(aplus*vminus+aminus*vplus)
                assert p >= 2*s*s*aplus*aminus*CP
                assert determinant >= 2*s*aplus*aminus*CD
                error_box_cases+=1

    # Positive Gram matrices do not bound the electric fraction in [0,1].
    fractions=[]
    for A,B,C in [(F(1),F(5),F(-2)),(F(5),F(1),F(-2))]:
        assert A*B-C*C>0
        fractions.append((A+C)/(A+2*C+B))
    assert fractions==[F(-1,2),F(3,2)]
    # A retained positive diagonal channel is insufficient by itself.
    assert F(1)*F(1)>0
    assert F(1)*F(1)-F(9)*F(9)<0
    # The anchor-versus-error gate needs L>2E, not merely L>E.
    L,E=F(3),F(2)
    assert L>E and L-E<=E
    assert F(5)-E>E

    print(json.dumps({
        "status":"pass",
        "full_four_spinor_readout_checks":readout_checks,
        "exact_polynomial_identities":5,
        "same_spin_terms_in_original_p":0,
        "positive_gram_cases":gram_cases,
        "frequency_error_box_vertices":error_box_cases,
        "R":str(R),"r":str(r),"eta_over_s":str(h),
        "physical_p_lower_coefficient":str(2*CP),
        "physical_delta_lower_coefficient":str(2*CD),
        "s":str(s),
        "negative_controls":{
            "same_spin_term_not_retained":True,
            "mixed_terms_not_dropped":True,
            "electric_fraction_not_assumed_between_zero_and_one":True,
            "positive_diagonal_channel_alone_not_sufficient":True,
            "factor_two_in_anchor_margin_required":True
        },
        "original_gauge_integrals_evaluated":0,
        "physical_polarization_hypothesis_verified":False,
        "physical_endpoint_sign_certified":False,
        "scope":"Exact source algebra and conditional enclosure arithmetic only."
    },indent=2,sort_keys=True))

if __name__=="__main__":
    main()
