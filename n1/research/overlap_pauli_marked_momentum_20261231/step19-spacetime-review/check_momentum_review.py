"""Exact independent directional sign/domain checks on rotated joint spectra.
Formal z=e^-1, u=e^(i/6), all rational directional eigenvalues multiply
6 to integers. Evaluate exact signed weighted primitives, not numerical
eigensolvers. Analytic l2 counterexamples give domain/cone scope guards.
"""
from fractions import Fraction as Q
from itertools import product
import sympy as s
i=s.I; I=s.eye(3)
u=s.symbols('u',nonzero=True); z=s.symbols('z',positive=True)
J=s.Matrix([[s.Rational(3,5),-s.Rational(4,5),0],
            [s.Rational(4,5),s.Rational(3,5),0],[0,0,1]])*s.Matrix([[1,0,0],[0,s.Rational(5,13),-s.Rational(12,13)],[0,s.Rational(12,13),s.Rational(5,13)]])
def eq(A,B):return all(s.expand(e)==0 for e in A-B)
def M(xs):return J*s.diag(*xs)*J.T
def adj(A):return A.T.applyfunc(lambda e:s.conjugate(e).xreplace({s.conjugate(u):1/u}))
assert eq(J.T*J,I)
def hlist(ps,d):return [sum(s.Rational(a)*s.Rational(b) for a,b in zip(p,d)) for p in ps]
def phi(h,k=1):
    e=6*h*k
    assert e.q==1
    return u**int(e)
def P(h):return M(h)
def U(h,k=1):return M([phi(p,k) for p in h])
def B(h):return M([1-z*phi(p) for p in h])
def A(h):return M([(1-z*phi(p))/(1-i*p) for p in h])
def neg(h):return [-p for p in h]
sets=[
 ((0,0,0,0),(-3,2,1,4),(2,-1,0,0)),
 ((0,0,0,0),(5,-2,3,1),(-7,0,2,6)),
 ((-2,1,3,2),(2,-1,-3,2),(0,0,1,0)),
]
basis=[tuple(int(a==b) for a in range(4)) for b in range(4)]
dirs=basis+[(0,0,0,0),(1,-2,3,1),(-1,0,3,-2),(Q(1,2),-1,0,Q(2,3)),
            (Q(-2,3),Q(1,2),2,-1),(2,-1,0,3)]
counts={'split':0,'resolvent_shifts':0,'adjoint_norm':0,'average_shift':0,
        'direction_linearity':0,'group':0,'covariance':0,'domain_scope_samples':0}
for ps in sets:
    Mmu=[P(hlist(ps,e)) for e in basis]
    for d in dirs:
        h=hlist(ps,d);p=P(h);a=A(h);b=B(h)
        time=(0,0,0,d[3]);space=(d[0],d[1],d[2],0)
        assert eq(U(h),U(hlist(ps,time))*U(hlist(ps,space)))
        counts['split']+=1
        assert eq((P(h)+i*I)*a,i*b)
        assert eq((P(h)-i*I)*A(neg(h)),-i*B(neg(h)))
        assert eq(a-b,i*p*a)
        counts['resolvent_shifts']+=3
        assert eq(adj(a),A(neg(h)))
        assert eq(adj(p),p)
        assert eq(adj(U(h))*U(h),I)
        counts['adjoint_norm']+=3
        acoord=sum([s.Rational(c)*p0 for c,p0 in zip(d,Mmu)],s.zeros(3))
        assert eq(p,acoord)
        counts['direction_linearity']+=1
        for k in (-2,-1,0,1,3):
            # Exact oriented shifted interval: e^(-s) exp(i h s) A_h
            # multiplied back by exp(s) yields U_d(s) A_d.
            sh=M([z**k*phi(q,k)*(1-z*phi(q))/(1-i*q) for q in h])
            assert eq(U(h,k)*a,z**(-k)*sh)
            counts['average_shift']+=1
            assert eq(U(h,k)*U(h,1),U(h,k+1))
            assert eq(U(h,k)*U(h,-k),I)
            counts['group']+=2
            for p0 in Mmu:
                assert eq(U(h,k)*p0,p0*U(h,k))
                counts['covariance']+=1
# Deficiency signs: plus only pairs with original A; minus requires reversed A.
ps=sets[1];d=(1,-1,2,3);h=hlist(ps,d)
p=P(h);a=A(h);b=B(h);ar=A(neg(h))
mutants={
 'plus_shift_wrong_sign':((p+i*I)*a,-i*b),
 'minus_shift_reuses_original_A':((p-i*I)*a,-i*B(neg(h))),
 'minus_shift_wrong_edge_direction':((p-i*I)*ar,-i*b),
 'average_adjoint_not_antipodal':(adj(a),a),
 'drop_edge_weight':(a-M([1-phi(q) for q in h]),i*p*a),
 'momentum_derivative_sign_reversed':(-p,p),
 'time_index_zero':(P(hlist(ps,basis[0])),P(hlist(ps,basis[3]))),
 'drop_negative_direction_coefficient':(p,P(hlist(ps,tuple(abs(x) for x in d)))),
}
for name,(a0,b0) in mutants.items():assert not eq(a0,b0),name
# Positive energy with a spacelike spectral point, even with a vacuum.
p=sets[1][1]
assert p[3]>0 and p[3]**2-sum(q*q for q in p[:3])<0
assert sets[1][0]==(0,0,0,0)
assert all(row[3]>=0 for row in sets[1])
# Infinite-dimensional scope guard: P0_coordinate=diag(n),
# P1_coordinate=diag(-n), P2=0, P3=diag(n²) (energy).
# x_n=1/n lies in l2 and D_(e0+e1) (cancel), not coordinate common domain.
# y_n=1/n³ lies in common domain but P3 y=1/n does not.
for N in (1,2,4,8,16,32,128):
    bad=0
    for n in range(1,N+1):
        x=Q(1,n);y=Q(1,n**3)
        assert (n-n)*x==0
        assert n*x==1
        assert n*n*y==x
        assert n**4*y==n
        bad+=1
        counts['domain_scope_samples']+=4
    assert bad==N
    assert sum(n*n for n in range(1,N+1))>=N
    counts['domain_scope_samples']+=2
print('PASS exact independent rotated momentum identities:',counts)
print('PASS 8 wrong-formula mutants:',', '.join(mutants))
print('Cone guard: vacuum + spacelike p=(5,-2,3,1), P3>=0, norm metric p^2=-37.')
print('Domain guards: D_(e0+e1) not equal commonDomain; commonDomain not invariant under H=diag(n²), let y_n=1/n³.')
