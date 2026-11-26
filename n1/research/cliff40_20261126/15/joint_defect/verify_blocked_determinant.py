#!/usr/bin/env python3
"""Exact finite controls for the complete blocked determinant theorem.

No floating-point arithmetic. The analytic proof establishes all-field
and volume-uniform statements; these fixtures verify displayed identities
and signs on finite matrices, with their narrower scope recorded below.
"""
from __future__ import annotations
import json
from pathlib import Path
import sympy as s

HERE = Path(__file__).resolve().parent


def gammas():
    p = (s.Matrix([[0, 1], [1, 0]]),
         s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1))
    return (s.kronecker_product(p[2], s.eye(2)),) + tuple(
        -s.kronecker_product(p[1], a) for a in p)


def tr(a):
    return s.cancel(s.trace(a))


def comm(a, b):
    return a*b-b*a


def anti(a, b):
    return a*b+b*a


def zero(a):
    return all(s.cancel(v) == 0 for v in a)


def scalar_constants():
    b, M, a = s.symbols('b M a', positive=True)
    identity = a*a/((M+b)*a-M*b)-4*M*b/(M+b)**2
    rhs = ((M+b)*a-2*M*b)**2/((M+b)**2*((M+b)*a-M*b))
    assert s.cancel(identity-rhs) == 0
    m = s.Symbol('m', real=True)
    q = s.cancel(((m+9)-(m+s.Rational(1,54)))/
                 ((m+9)+(m+s.Rational(1,54))))
    assert q == 485/(108*m+487)
    qmax = q.subs(m, -s.Rational(1,108))
    assert qmax == s.Rational(485,486)
    z = s.cancel(1/(1-qmax*qmax))
    assert z == s.Rational(236196,971)
    assert z/8 == s.Rational(59049,1942)
    qflat = s.cancel(((m+9)-(m+s.Rational(1,2)))/
                    ((m+9)+(m+s.Rational(1,2))))
    assert qflat == 17/(4*m+19)
    assert qflat.subs(m, -s.Rational(1,108)) == s.Rational(459,512)
    return {'all_compact_q': str(q), 'window_q': str(qmax),
            'window_even_resolvent': str(z),
            'flat_q': str(qflat),
            'flat_window_q': str(qflat.subs(m,-s.Rational(1,108)))}


def sharpness_fixture(gamma):
    # Auxiliary 24-dimensional Clifford/color matrix, not a lattice claim.
    color = s.eye(3)
    B = s.kronecker_product(s.eye(4), color, s.diag(1,4))
    G = s.kronecker_product(gamma[1], color,
                           s.Matrix([[0,2],[-2,0]]))
    A = B*B-G*G
    E = comm(B,G)
    H = (B+G).conjugate().T*(B+G)
    assert H == A+E
    inverse_sqrt = s.diag(*[1/s.sqrt(A[i,i]) for i in range(24)])
    X = s.simplify(inverse_sqrt*E*inverse_sqrt)
    assert X*X == s.Rational(9,25)*s.eye(24)
    q = s.Rational(3,5)
    assert zero((q*A-E).det()*s.eye(1))
    assert zero((q*A+E).det()*s.eye(1))
    pf_ratio = s.Integer(8)**6
    scalar_comparator = s.Integer(100)**3
    assert (B+G).det() == pf_ratio**2
    assert A.det() == scalar_comparator**4
    assert pf_ratio == 262144
    assert pf_ratio/scalar_comparator == s.Rational(16,25)**3
    return {'scope':'auxiliary full spin/color sharpness fixture',
            'dimension':24, 'full_spin':4, 'full_color':3,
            'relative_square':'9/25 I', 'sharp_q':str(q),
            'normalized_pfaffian':str(pf_ratio),
            'comparator':str(scalar_comparator),
            'ratio':str(pf_ratio/scalar_comparator)}


def rotation(axis,c,t):
    out=s.eye(3)
    pair=[i for i in range(3) if i !=axis]
    i,j=pair
    out[i,i]=c;out[j,j]=c;out[i,j]=-t;out[j,i]=t
    assert out.T*out == s.eye(3)
    assert out.det()==1
    return out


def exact_noncommuting_marks(gamma):
    # One-site four-axis rational SU(2)-adjoint shifts check operator algebra.
    # All twelve spin/color entries remain; Q=I is an auxiliary positive block.
    shifts=[rotation(0,s.Rational(3,5),s.Rational(4,5)),
            rotation(1,s.Rational(5,13),s.Rational(12,13)),
            rotation(2,s.Rational(7,25),s.Rational(24,25)),s.eye(3)]
    axes=[s.Matrix([[0,0,0],[0,0,-1],[0,1,0]]),
          s.Matrix([[0,0,-1],[0,0,0],[1,0,0]])]
    grad=[(T-T.T)/2 for T in shifts]
    W=sum((s.eye(3)-(T+T.T)/2 for T in shifts),s.zeros(3))
    B=s.kronecker_product(s.eye(4),W+s.eye(3))
    G=sum((s.kronecker_product(gamma[i],grad[i]) for i in range(4)),
          s.zeros(12))
    A=B*B-G*G; E=comm(B,G); L=B+G; H=L.conjugate().T*L
    assert H==A+E
    assert L*L.conjugate().T==A-E
    gamma5=gamma[0]*gamma[1]*gamma[2]*gamma[3]
    chirality=s.kronecker_product(gamma5,s.eye(3))
    assert chirality*chirality==s.eye(12)
    assert chirality*A*chirality==A
    assert chirality*E*chirality==-E
    assert not zero(E)
    curvature=A-B*B-s.kronecker_product(s.eye(4),
                     sum((-g*g for g in grad),s.zeros(3)))
    assert not zero(curvature)
    invA=A.inv();invH=H.inv(); X=invA*E
    assert tr(X)==0 and tr(X**3)==0 and tr(X**5)==0
    Z=(s.eye(12)-X*X).inv();Y=(s.eye(12)+X).inv()
    assert zero(Y-(s.eye(12)-X)*Z)
    assert zero(invA*Y-Y*invA) is False  # never commute inverse and relative X
    assert zero((A+E).inv()-Y*invA)
    assert zero(L.inv()-Y*invA*(B-G))
    assert s.cancel((s.eye(12)+X).det()**2-(s.eye(12)-X*X).det())==0
    dB=[];dG=[]
    for axis in range(2):
        Tp=axes[axis]*shifts[axis]
        dW=-(Tp+Tp.T)/2
        dB.append(s.kronecker_product(s.eye(4),dW))
        dG.append(s.kronecker_product(gamma[axis],(Tp-Tp.T)/2))
    dA=[anti(B,h)-anti(G,k) for h,k in zip(dB,dG)]
    dE=[comm(h,G)+comm(B,k) for h,k in zip(dB,dG)]
    dL=[h+k for h,k in zip(dB,dG)]
    dH=[l.conjugate().T*L+L.conjugate().T*l for l in dL]
    for i in range(2):
        assert zero(dH[i]-dA[i]-dE[i])
    Auv=anti(dB[0],dB[1])-anti(dG[0],dG[1])
    Euv=comm(dB[0],dG[1])+comm(dB[1],dG[0])
    Huv=dL[0].conjugate().T*dL[1]+dL[1].conjugate().T*dL[0]
    assert zero(Huv-Auv-Euv)
    alpha=[invA*h for h in dA]; beta=[invA*h for h in dE]
    alpha_uv=invA*Auv;beta_uv=invA*Euv
    first=[]
    for i in range(2):
        direct=(tr(invA*dA[i])-tr(invH*dH[i]))/4
        paired=tr(Z*(X*beta[i]-X*X*alpha[i]))/4
        assert s.cancel(direct-paired)==0
        first.append(s.cancel(direct))
    direct_second=(tr(invA*Auv)-tr(invA*dA[1]*invA*dA[0])
                   -tr(invH*Huv)+tr(invH*dH[1]*invH*dH[0]))/4
    paired_second=tr(Z*(X*beta_uv-X*X*alpha_uv)
                     +Y*(alpha[1]+beta[1])*Y*(alpha[0]+beta[0])
                     -alpha[1]*alpha[0])/4
    assert s.cancel(direct_second-paired_second)==0
    wrong_without_comparator=tr(Z*(X*beta_uv-X*X*alpha_uv)
                     +Y*(alpha[1]+beta[1])*Y*(alpha[0]+beta[0]))/4
    assert s.cancel(wrong_without_comparator-direct_second)!=0
    assert first[0]!=0 and first[1]!=0 and direct_second!=0
    return {'scope':'one-site rational adjoint-shift algebra fixture; not an admitted physical lattice',
            'dimension':12, 'full_spin':4,'full_color':3,
            'noncommuting_spin_curvature_nonzero':True,
            'chiral_odd_traces':[1,3,5],
            'first_mark_u':str(first[0]),'first_mark_v':str(first[1]),
            'mixed_mark_uv':str(s.cancel(direct_second)),
            'omitted_comparator_response_rejected':True,
            'reordered_resolvent_rejected':True}


def flat_block_witness():
    T=s.zeros(6)
    for i in range(6):T[i,(i+1)%6]=1
    derivative=(T-T.T)/2
    P=s.diag(s.ones(3)/3,s.ones(3)/3)
    defect=comm(P,derivative)
    assert not zero(defect)
    defect_norm2=tr(defect.T*defect)
    assert defect_norm2>0
    internal=s.Rational(1,2)*s.Matrix([[1,-1,0],[-1,2,-1],[0,-1,1]])
    x=s.Symbol('x')
    assert s.factor(internal.charpoly(x).as_expr())==x*(2*x-1)*(2*x-3)/4
    return {'scope':'six-site flat block commutator, tensor witness for full four-dimensional operator',
            'squared_Hilbert_Schmidt_norm':str(defect_norm2),
            'nonzero_entry_0_0':str(defect[0,0]),
            'internal_Wilson_eigenvalues':['0','1/2','3/2']}


def full_Q_derivative_fixture(gamma):
    # Independent polynomial path checks every product term in Q†Q.
    u,v=s.symbols('u v',real=True)
    Q0=s.Matrix([[1,s.Rational(1,2),0],[0,1,s.Rational(1,3)]])
    Qu=s.Matrix([[0,1,1],[1,0,0]])
    Qv=s.Matrix([[1,0,0],[0,1,-1]])
    Quv=s.Matrix([[1,1,0],[0,-1,1]])
    Q=Q0+u*Qu+v*Qv+u*v*Quv
    exact=s.diff(Q.T*Q,u,v).subs({u:0,v:0})
    full=Quv.T*Q0+Qu.T*Qv+Qv.T*Qu+Q0.T*Quv
    assert exact==full
    assert exact!=Quv.T*Q0+Q0.T*Quv
    return {'scope':'rectangular polynomial-average derivative algebra only',
            'mixed_Q_derivative_terms':4,
            'missing_cross_terms_rejected':True}


def main():
    gamma=gammas()
    report={'arithmetic':'exact SymPy rationals and Gaussian integers',
            'constants':scalar_constants(),
            'sharpness':sharpness_fixture(gamma),
            'noncommuting_marks':exact_noncommuting_marks(gamma),
            'flat_block':flat_block_witness(),
            'averaging_marks':full_Q_derivative_fixture(gamma),
            'all_checks_passed':True,
            'exclusions':['No all-scale closure inferred from finite controls',
                          'No physical gauge measure replaced by an auxiliary fixture',
                          'No local heat-trace positivity claim',
                          'No score or milestone completion']}
    encoded=json.dumps(report,indent=2)+'\n'
    (HERE/'blocked_determinant_certificate.json').write_text(encoded)
    print(encoded)


if __name__=='__main__':main()
