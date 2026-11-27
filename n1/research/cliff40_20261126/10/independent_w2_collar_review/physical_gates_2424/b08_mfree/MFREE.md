# Source-specific matrix-free acquisition for actual B08 near/far positive norms
Physical context: original AP θ=0 Wilson–Majorana transfer with the complete χ, χ^E spatial sink strips and true full point χ on the reflected side, N36 t12. Bound targets from the prior exact spectral split; actual interacting source values still missing. No sampling/GPU/Git.

## Work on doubled trace states, without eigenvectors
Use a certified positive upper bound for ||T|| and rescale T to ≤1; rescale each two-step marked strip by the square of the same scale and Z by its Nth power. L(X)=TX and R(X)=XT are commuting positive contractions on Hilbert–Schmidt vectors. At formal joint eigen pair (x,y), let B=L²−R², Qη=(L−R)(L+R+ηI)^−1. The formulas below can be evaluated in degrees of L,R using only actual physical transfer operations. Do not use the field Dirac eigenvalues or the orbit's two-state Ising transfer instead.

For one complete spinor component strip A (or reflected point-source adjoint component), dress once V=L⁴R⁴A. Define positive weighted sector forms
```
E(U) = [||L⁷ R U||₂² + ||L R⁷ U||₂²]/(2Z).
F(U) = Σ_{j=0}^5 < L^(5−j)R^j B U, LR L^(5−j)R^j B U >/(4Z).
```
E(V) is the exact full w_s source RMS-square on the same original geometry. F(V) is the exact full −h_s source RMS-square; the physical symmetric slope at N36,t12 has the identity
```
−h_s(x,y) = (x²−y²)(x²¹ y⁹−x⁹ y²¹)/(4Z)
           = (x²−y²)² Σ_{j=0}^5 x^(19−2j) y^(9+2j)/(4Z).
```
Thus the far fallback is already positive as a sum of actual trace forms, no spectral decomposition. Taking QηV as U supplies the same forms weighted additionally by qη². Sum these energies over all four components per actual physical strip. E(A), F(A) are shorter-source trace forms with the SAME N36 partition units (not separately normalized shorter periods). With at least one positive transfer power on each side they use bounded marked-strip matrices and trace-class products; an undamped A does not have to be Hilbert–Schmidt.

## Near/far majorants and low joint-spectrum reserve
Set a=η=1/8 and ξ_*=(1−.99)/(1+.99)=1/199. On x+y≥a, ξ=|x−y|/(x+y)≤(1+η/a)|qη|=2|qη|. On x+y<a the eight folded powers from V yield (xy)^8≤(a²/4)^8=2^-64. Therefore for each physical source family:
```
E_near  = ⟨ξ w_s 1_{ξ≤ξ_*}⟩_A
              ≤ 2√[E(V) E(QηV)] + 2^-64 E(A),
E_far   = ⟨(−h_s) 1_{ξ>ξ_*}⟩_A
              ≤ min[ F(V), 4 ξ_*^-2 F(QηV)+2^-64 F(A) ] .
```
Use one true strip at a time, then add four components (or use CS after summing). The first bound deliberately drops near localization in the high-sum majorant; it can be conservative if far transitions carry large weight. Optional tighter far majorant on the high-sum region is 2 qη²/(qη²+(ξ_*/2)²), another positive resolvent, but its condition number is about 158,405 and no extra solve is proposed. The 2^-64 coefficient is *relative to measured shorter-source norms*, not an absolute small number, and no approximation is represented as equality. When existing norm bounds do not pass the threshold, use a sharper analytic filter or actual directed overlaps; not more optimistic source assumptions.

## One solve per component, physical work accounting
Solve (L+R+ηI)X=V once, then QηV=(L−R)X for both positive moments. The spectrum lies in [1/8,17/8], condition≤17, Chebyshev convergence ratio <5/8. Degree-64 residual polynomial gives ||X−X_64||₂≤16(5/8)^64 ||V||₂<1.382e−12 ||V||₂ in exact arithmetic. For any actual numerical X*, compute a directed residual ε=||V−(L+R+η)X*||₂/η; since ||L−R||≤1, this directly encloses QηV deviation. Positive form values then drift by at most ||D_form|| ε (2||U*||₂+ε); e.g. norm of E form ≤1/Z, F ≤(6/4)/Z in these units. Use a stable Chebyshev/Krylov recurrence numerically, or the explicit exact polynomial in the test; an unchecked residual is not a receipt.

Forecast: 3 actual source families ×4 spinor components =12 solves; at 64 iterations each and two T applications per doubled step, ≤1,536 applications of a physical transfer on one side of a dressed source state for solves. A conservative uncached but reuse-within-form schedule adds ≤194 T applications per component (staging 8; E on V and QV 32; F on both 92; shorter E(A)16 and F(A)46), total ≤3,864 at one mass/chart row. Certificate residual and actual source assembly are separate costs. These are **operator actions on a Hilbert–Schmidt state or contracted strip**, not ≤3,864 scalar lattice matvecs: an explicit HS matrix on d states can cost d columns per action and O(d²) storage. Matrix-free power/trace contraction avoids mandatory diagonalization but does not solve that representation problem. PR105's angular state-space ceiling before Gauss projection is 2^(6N³)[Σ_(l=0)^L (l+1)²]^(3N³); at N36 the exponent has 139,968 spatial bonds. This is a rigorous finite representation limit, not an engineering claim about the lower actual physical dimension or time.

## Required evidence before replacing the original operator
True original signed/AP Z normalization and actual complete source deck are prerequisites. Evidence needed includes a checked spectral upper bound for T, actual action and two-step marks, gauge/fermion/Fock representations, certified dressed source errors and normalizer interval, directed transfer-application errors, and trace/HS representation (or explicit certified contractions). If using compressed T', ||T−T'||≤δ controls Q displacement by ≤4δ/η with both positive contractions: Q−Q'=(L−R−L'+R') S^-1+Q'(S'−S)S^-1. It does not control ||V−V'||_2 or trace errors by itself. PR105 proves angular cutoff comparison on an admitted logarithmic family for sufficient N with constants and marked trace words, but its quoted asymptotics do not supply this literal N36 fixed β row, these shorter-source norms, or the required numerical moment intervals. Need a certified applicability bridge before claiming a substitute. The earlier signed 2×3 Ward columns, anti overlap directions, and same-chart mass coverage remain unpaid; positive norm envelopes alone produce only errors.

Replay `python3 -W error -B check.py > mfree.json`. A 5×5 exact rational noncommuting marked source, rotated positive transfer with near/far/low-sum controls, validates non-diagonalization polynomial solve through the residual and exact trace algebra against independent known eigen coordinates. Runtime ~0.10s is not a physical benchmark. No actual χ transfer source moments, resource measurement, sampling, GPU or Git.
