# C15: local L² transgression current across the full first-block terminal collar

Work on the original fixed b=3 Gaussian block, even periods compatible with the ternary blocks, \(\beta=4\log N\), true AP fine operator and rooted \(P\). The **positive terminal scalar** probability here is proportional to \(e^{-\beta S}w\,p_A\), with literal collar \(w\), Haar gauge links and \(p_A=|\operatorname{Pf}(C(D+P))|\). This is the native first-block terminal scalar, not the massless fine sea law and not the gauge-integrated Wilsonian log.

1. The actual whole-collar uniform gap is provided by [the first physical gap](../overlap/C01_FIRST_PHYSICAL_GAP.md). The relative endpoint pressure proof in [the terminal log-Pf comparison](2026-12-06-1942-c15-good-terminal-pressure.md) uses only the gapped Wilson sign, uniform accretivity of this terminal pivot and fixed-diameter transported paths. All now hold on the literal support, so the bound \( |\log(p_A(U)/p_A(1))|\le C S+CVe^{-cN}\) applies over the whole support of this first-block law. There is no additional capture-restriction partition cost.

2. In [the axial and chessboard estimate](c15_axial_pressure_and_local_source_1942.md), the pure capped reference satisfies \(\log Z_{\mathrm g}(\beta)=-(9/2)V\log\beta+O(V)\) and fixed-additive shifts have log-partition difference \(O(V/\beta)\) by convexity. Applying the Pf comparison both ways transfers the pure exponential tail moment (on each of the finitely many tile types) to the first-block terminal law with additive cost \(O(V/\beta+Ve^{-cN})\) in its log. Jensen for the sum of the positive tilted energies, then translation in the common block/tile subgroup or summation over the finitely many residue types, gives
\[
 E_T[e_p{\bf1}_{\beta e_p\ge r}]
 \le {C\over\beta}(e^{-cr}+\beta^{-1}+e^{-cN}).
\]
Integrating over \(r/\beta\) up to the bounded face energy gives \(E_T[e_p^2]\le C\beta^{-2}+C\beta^{-1}e^{-cN}\) on every residue class. No RP property of the terminal Pf weight has been used.

3. Use the pointwise current from the [original transgression](2026-12-07-0012-c15-local-index-transgression.md) with its exact relative-to-free quadratic local bound \(|J_U(e)-J_0(e)|\le C\sum_p e^{-c d(e,p)}e_p+C e^{-cN}\) after routing its exponentially decaying pair flux. The free current has zero divergence. Apply Minkowski using the true moment above:
\[
 \sup_e\|J_U(e)-J_0(e)\|_{L^2(T)}\le C\beta^{-1}+C e^{-c'N}.
\]
The same bound holds for its conditional projection on any actual exterior sigma field by contraction. Consequently for arbitrary discrete texture f the \(L^2(T)\) error of the exact charge-density difference obeys \(\|\langle f,\widetilde m-q\rangle\|_2 \le (C\beta^{-1}+C e^{-c'N})\sum_e|\nabla_e f|\) in the matching trace normalization. This sharpens the previously stated local \(O(\beta^{-1/2})\) bound on this whole first-block collar; it is an ordinary \(L^2\) estimate with an \(\ell^1\) derivative norm, not a static susceptibility result. A bound with \(\|\nabla f\|_{\ell^2}\) still needs volume-summable covariance of the actual current. Establishing the same theorem at later depth or for a gauge-integrated logarithm also needs further endpoint control.

No score or rubric changes.
