# Independent native AI review and exact replay

Issue #300 D06 / PR #303, human Renko6626, original Wilson–Majorana. Input `4299c2cf6081c6c6c66993aa7de4195409afa3d9`. Primary derivation native Dot root, independent Astra source/local elliptic supplier fresh_scope_audit, independent annular/conditional gap investigation astra_measure, independent mathematical referee proof_audit, independent exact finite lane astra_exact; root integrated and replayed. No Codex. AI review, not human refereeing or an analytic theorem formalized in Lean.

**PASS** exact final `parallel_block_poisson.md` SHA256 `092a2958d79d0f890a7cdb9b042e2461126f1a84ba0e28c8d50c7b3dfd809156`. Referee checked active cube spacing including unused period remainder, conditional product and complete-read growth, symmetry and PSD contraction of joint projections, exact polynomial factor/locality and Chebyshev tail, fourth-jet Fourier domination, weighted band and guarded conditional-source squared-norm estimate, same-K dyadic sufficient first-order global Poisson condition, finite-rank one-link tilt, uniform S³ conditional Poincare and local inverse, distinct worst-exterior TV obstruction and D09 source scope. Initial mathematical draft `ab0b5bc1c3756d94844692be708bc4144b0430fec166f2ec7f48f176bb8590ca` passed, referee requested explicitly distinguishing one common selected mass from a normalized average; corrected and independently verified final hash. No other corrections. Local conditional inverse is not whole-law global A inverse, and auxiliary band cannot be interpreted as physical energies.

Finite proof support:
* `ChebyshevFilterAlgebra.lean` SHA256 `4f6428397be42d8959d17d846d385e10eb6d84515ef871e7cc379dfef0dcf381`. Nine declared helpers, notably actual polynomial factor existence from p.eval 1=1 (not a postulated factor), endpoint, projection complements, average forms and product-fibre identity. Native Astra lane and root both ran actual Lean 4.36.0 with Mathlib `lake env lean -t0 -DwarningAsError=true <absolute module path>`, exit 0. factor_ring depends on [propext, Quot.sound]; remaining eight [propext, Classical.choice, Quot.sound], no sorryAx. Locality, Hilbert spectral theorem, continuum estimates remain independently reviewed analytic math, not claimed formalized.
* `verify_chebyshev_filter.py` SHA256 `53152a11e702ea47a86d12ed693b5dbe150f8a8c1cc86d53033c5d7abfd61b99`, both independently ran `python3 -I -B verify_chebyshev_filter.py` exit 0:
```
Chebyshev factor polynomials, spectral interval points (64, 832)
conditional factor entries, projections, average symmetries, disjoint active products, support powers, distant exact filter zeros, nearby nonzero controls (10880, 24, 12, 2428, 20, 40, 78)
```
14,378 counted exact controls; finite spin rings are auxiliary non-Wilson illustrations, not physical gauge ensemble. Root additionally ran this exact rational/SymPy check for finite separated 2-site active groups and the finite adjoint hop rank:
```python
from fractions import Fraction as Q
from itertools import product
import sympy as s
# One-dimensional illustrative Gibbs law with two separated 2-site active blocks.
n=8; states=list(product((-1,1),repeat=n)); W=[Q(2)**sum(t[i]==t[(i+1)%n] for i in range(n))*Q(3,2)**sum(v==1 for v in t) for t in states]
Z=sum(W); W=[w/Z for w in W]; count=0
ip=lambda f,g:sum(w*a*b for w,a,b in zip(W,f,g))
marks=[[Q(t[i]) for t in states] for i in range(n)]
mu=ip(marks[0],[Q(1)]*len(states))
marks=[[u-mu for u in f] for f in marks]
avgF=[Q(0)]*len(states); avgR=avgF.copy(); avgB=avgF.copy()
for shift in range(n):
    blocks=[{(shift+i)%n,(shift+i+1)%n} for i in (0,4)]
    I=set.union(*blocks); E=sorted(set(range(n))-I); fibers={}
    for j,t in enumerate(states):fibers.setdefault(tuple(t[i] for i in E),[]).append(j)
    def P(f):
        ans=[Q(0)]*len(states)
        for ids in fibers.values():
            m=sum(W[j]*f[j] for j in ids)/sum(W[j] for j in ids)
            for j in ids:ans[j]=m
        return ans
    # Positive block product conditional even if within each block correlated.
    for i,j in product(*[sorted(b) for b in blocks]):
        residual=[a-b for a,b in zip(marks[j],P(marks[j]))]
        assert ip(marks[i],residual)==0; count+=1
    F=[sum(marks[i][j] for i in I) for j in range(len(states))]
    B=P(F); R=[a-b for a,b in zip(F,B)]
    assert ip(B,R)==0;count+=1
    for j in range(len(states)):
        avgF[j]+=F[j]/n;avgB[j]+=B[j]/n;avgR[j]+=R[j]/n
for j in range(len(states)):
    assert avgF[j]==sum(marks[i][j] for i in range(n))*Q(1,2)
    assert avgF[j]==avgB[j]+avgR[j]
    count+=2
# Spin± projectors and actual relative adjoint SO3 rotations about axes.
p=s.diag(1,1,0,0);q=s.eye(4)-p
C=[s.Matrix([[1,0,0],[0,0,-1],[0,1,0]]),s.Matrix([[0,0,1],[0,1,0],[-1,0,0]]),s.Matrix([[0,-1,0],[1,0,0],[0,0,1]])]
for U in [s.eye(3)]+C:
    for V in [s.eye(3)]+C:
        delta=V-U
        d=s.zeros(24)
        d[:12,12:]=s.kronecker_product(p,delta)
        d[12:,:12]=s.kronecker_product(q,delta.T)
        assert d.rank()<=8
        D=s.eye(24); Dp=D+d; assert (Dp.T*Dp-D.T*D).rank()<=16
        count+=2
print('parallel block exact aggregate / cross-fibre and link rank controls', count)

```
Output `parallel block exact aggregate / cross-fibre and link rank controls 584`; total 14,962 counted exact controls.

Independent source lane checked donor no-overlap-transfer and new D09 bounded-history scope. Separate astra_measure found the prior continuous H dyadic invoice and conditional gap estimate still insufficient to provide actual global A or H coboundary, and local conditioned powers introduce exterior dependence. New work does not complete D06 nor change its grade. All finite tests check only their exact finite statements.
