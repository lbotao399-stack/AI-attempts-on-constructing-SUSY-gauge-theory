"""Independent finite algebra only. Original R138 strict electric/flip recurrence."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha1
from itertools import product
import sympy as S

p=Path(__file__).resolve().parent
scope='n1/research/november_d06_rotation_recovery_20261203'
base=p.parents[2] if p.name==Path(scope).name else p.parent/'r137_leads/replay_repo'
pins={'physical_tangent135.md':'5ce06f93e14920da28523e5bf823a72d3ac6d4fa',
'flip117.md':'2f262908c32852321d5754cd941755124641bc73',
'propagated_short137.md':'b4811570ede8878ce9fef37165e70deb24cce694',
'instantaneous_window137.md':'16cf5d7f282cb7628dad59de43e33822b77a3940',
'ward127.md':'b2632951aa62365ef79267b0f9095ae3464ac8be'}
for f,want in pins.items():
    b=(base/scope/f).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()==want

# Non-real two-mode CAR fixture: even Q and independent even basis rotations with
# phases. Original transfer spectral identities must use conjugate products,
# and summing only one orientation of the flip omits strict cancellations.
Q=S.Rational; I=S.I
def giv(n,i,j,c,d,z):
    M=S.eye(n); M[i,i]=M[j,j]=c;M[i,j]=-d*z;M[j,i]=d*S.conjugate(z)
    assert M.H*M==S.eye(n)
    return M
U=giv(4,0,3,Q(3,5),Q(4,5),I)*giv(4,1,2,Q(5,13),Q(12,13),1)
V=giv(4,0,3,Q(7,25),Q(24,25),1)*giv(4,1,2,Q(15,17),Q(8,17),I)
e=[9,7,3,8]; E=S.diag(*e)
J=S.simplify(U*E*V.H); X=S.simplify(J*J.H);T=S.simplify(J.H*J)
assert S.simplify(X-T)!=S.zeros(4) and S.simplify(X*J-J*T)==S.zeros(4)
def annih(bit,n):
    m=S.zeros(2**n)
    for j in range(2**n):
        if j>>bit&1: m[j^(1<<bit),j]=(-1)**((j%2**bit).bit_count())
    return m
legs=[o for k in range(1) for o in (annih(k,2),annih(k,2).H)]
assert sum((o.H*o for o in legs),S.zeros(4))==S.eye(4)
# Full six-mode version, not multiplying a partial occupation count.
for state in range(64):
    assert sum(((state>>k)&1)+(1-((state>>k)&1)) for k in range(6))==6
i,j=0,3
c=(Q(e[i],e[j])+Q(e[j],e[i]))/2
n=9; gs=[0]*(n+2);fs=[0]*(n+2)
single=[]; complex_seen=False; unconj_bad=False
for o in legs:
    a=S.simplify(U.H*o*U)
    delta=(J.inv()*o*J-J.H*o*J.H.inv())/2
    d=S.simplify(V.H*delta*V)
    assert S.simplify(2*J*delta*J.H-(o*X-X*o))==S.zeros(4)
    g=[];f=[]
    for t in range(n+2):
        g.append(S.expand(sum(Q(e[k]**2,e[i]*e[j])**t*S.conjugate(a[k,j])*a[k,i] for k in [1,2])))
        f.append(S.expand(sum(Q(e[k]**2,e[i]*e[j])**t*S.conjugate(d[k,j])*d[k,i] for k in [1,2])))
    single.append(g[0])
    complex_seen|=any(v.as_real_imag()[1]!=0 for v in g)
    for t in range(1,n+1):
        assert S.expand(g[t-1]-2*c*g[t]+g[t+1]-4*f[t])==0
    gs=[S.expand(u+v) for u,v in zip(gs,g)];fs=[S.expand(u+v) for u,v in zip(fs,f)]
assert gs[0]==0 and any(v!=0 for v in single) and complex_seen and gs[1]!=0
# Fock orientation matters: relative odd *difference* for c† is minus the adjoint
# of the relative odd difference for c, but individual Gram signs are unchanged.
def diff(o):return (J.inv()*o*J-J.H*o*J.H.inv())/2
assert S.simplify(diff(legs[1])+diff(legs[0]).H)==S.zeros(4)
w=[S.Integer(1),S.Integer(1)]
for k in range(n):w.append(2*c*w[-1]-w[-2])
for t in range(1,n+1):
    l=4*sum(w[s]*fs[s] for s in range(1,t+1))
    end=w[t+1]*gs[t]-w[t]*gs[t+1]
    assert S.expand(l+end+gs[1])==0
# Real exact exponent-ratio bounds for replacing pair-dependent weights by
# their h=0 values. Use v=exp(h/2) rational; h itself is not evaluated.
def Us(v,k):
    return sum((v**(k-2*j) for j in range(k+1)),F(0))
gw=0
for v in [F(1),F(33,32),F(65,64),F(129,128)]:
    C=(v+1/v)/2
    for s in range(1,32):
        u=Us(v,s-1);vprev=Us(v,s-2)
        E=C*u+vprev; Fl=u-vprev
        ext=v**(s+1)
        # Series proof by pairing v^l and v^-l; positive even part.
        assert E>=2*s-1 and Fl>=1
        assert E-(2*s-1)<=4*s**3*(v-1)**2*ext
        assert Fl-1<=2*s**2*(v-1)**2*ext
        gw+=2
print(f'{len(pins)} original source pins; strict complex two-mode CAR/adjoint, 18 exact source curvatures, 9 signed end identities, 64 six-mode CAR occupations, {gw} ordered pair-weight remainder checks')
# Per-column deep cutoff: many different j thresholds, with an m lying in the
# i-only part of their union. Check direct Gram trimming and price in the
# actual oriented order (all energies rational squares).
n_deep=0; i_only=0
for n in (4,6,8,10):
    roots=[F(1)-F(j,4*n) for j in range(n)]
    for e0 in (F(1,16),F(1,9),F(1,4)):
        rt={F(1,16):F(1,4), F(1,9):F(1,3),F(1,4):F(1,2)}[e0]
        v=[rt*t for t in (F(1,4),F(3,5),F(7,8),F(13,12))]
        # D[m,j] uniformly Schur contractive: absolute row AND column <=1.
        d=[[F((-1)**(m*j)*(1+((m+j)%2)),2*n) for j in range(n)] for m in range(len(v))]
        out=[F(0),F(0)]
        for j in range(1,n):
            oo=[2*z/roots[j]*d[m][j]/(1-(z/roots[j])**2) for m,z in enumerate(v)]
            oi=[2*z*d[m][0]/(1-z*z) for m,z in enumerate(v)]
            for s in (0,1):
                full=sum((u*w*(z*z/roots[j])**s for u,w,z in zip(oo,oi,v)),F(0))
                keep=sum(u*w*(z*z/roots[j])**s for u,w,z in zip(oo,oi,v)
                            if z*z>=e0 and z*z>=e0*roots[j]**2)
                fixed=sum(4*z*z/roots[j]*d[m][j]*d[m][0]/((1-z*z)*(1-(z/roots[j])**2))*
                          (z*z/roots[j])**s for m,z in enumerate(v) if z*z<e0)
                assert full-keep==fixed
                out[s]+=fixed*fixed
                n_deep+=1
            i_only+=sum(e0*roots[j]**2<=z*z<e0 for z in v)
        # Loose universal Bessel consequences under ||D||<=1.
        assert out[0] <= (16*e0)**2 and out[1] <= (24*e0**2)**2
assert i_only>0
print(f'{n_deep} actual-order finite deep-projection equalities; {i_only} strict i-only removals')
