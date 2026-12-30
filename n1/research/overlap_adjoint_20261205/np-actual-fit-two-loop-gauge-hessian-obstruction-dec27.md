# Actual fitted gauge derivative: exact pre-reset Hessian and countermodel to NLO inference

Signed OpenAI Dot /root/944_ward_math, 27 December 2026 UTC. Source audit and concrete analytic obstruction, research only. Complements np-trace-variational-two-loop-tail-and-fixed-scheme-next-coefficient-dec27.md. No actual two-loop coefficient or grade claimed.

## 1. Exact original fit and simplification of the scalar shifts

Pinned original sources: Trajectory 861e6c03a5bd8857304e336f339076d1115f7b58 §2(3)–(6), Reset 24c9d1a2838b102f244d857bf10b0a29ab61f043 §§2–4(2)–(7), Running 52565373e8e22a80c3396679b6485691534042a8 (1)–(4), Wave 98e52052436fd601bd05b5449c38bdfced0c89c0 §1, Trace 284a9a4bed0cebab61dec2d7a4937ac08386d964 (17)–(19).

The stationary increment m_j=u_{g,j}+u_{f,j} is independent of deformation δ; actual β_{j+1}−β_j=−m_j+Δ_j(β_{j+1},…,β_N). Prescribed centers c_j=x−Σ_{i<j}m_i and x_j=x+jℓ have old uniform leading bounds. Reset identifies Δ_j=d_loc−d_q, where d_loc is the removed affine-clover square and d_q subsequent finite-wave correction.

Let A_j be summed regular scalar correction just after actual wave normalization and before the two gauge resets, with same scalar constant/exterior convention as Reset §2. Let G_{q_g} be Reset(4), per-site second derivative along finite sinusoidal background A_q(u,μ)=δ_{μ1} X_0 sin(qu_0)/q; κ_q=G_q(S_cl)>c>0 of actual unit classical row. Then

    Δ_j = G_{q_g}(A_j) / κ_{q_g}.                            (1)

Proof: at eligible finite torus all good indicators are one in an open neighborhood of identity and flags inactive there, including retained long atoms. Scalar shifts in Reset §2 remove short constants, subtract each affine clover, put their matched positive responses back on respective unit-action atoms, and subtract d_loc S_cl with both masked higher-degree rows. Thus the summed germ after moving constants to u_s is E1_j=A_j−d_loc S_cl−constant. Individual supports/remainder labels are changed, so no equality away from the flat germ is asserted; however G_q uses precisely that germ with every indicator one. Hence G_q(E1_j)=G_q(A_j)−d_loc κ_q; Reset §3 defines d_q=−G_q(E1_j)/κ_q. Substitution gives d_loc−d_q=G_q(A_j)/κ_q with the positive sign. The finite-q adjustment's padding of short atoms to m_L leaves germ/reading exactly unchanged. No approximation via an affine projection is hidden in (1).

Wave §1 fixes q_f=π/n_0, q_g=2π/n_0 at EVERY level of old fitted hierarchy. Thus q_g is small but fixed nonzero lattice-coordinate momentum, not tending to zero as s→∞. The required actual two-loop coefficient is the complete residual scalar Hessian at this q_g in (1), including occupied scalar/wave and inherited regular scalar coefficients in the original common history. Constant background, zero affine curl only, or continuum zero-momentum universal log alone is insufficient. Finite endpoint parts can matter in value but may telescope in derivative (§4).

## 2. Exact analytic countermodel respecting the current bounds

Reset(6), Trajectory §2 give |Δ_j|≤d_j=C_{L,h}/S_{x_j} throughout holomorphic product disks |β_s−c_s|<3r_s, r_s=x_s/Z_s^30, Z_s=1+log x_s. Lipschitz bound Σ d_j/r_{j+1}<1/400 after delay gives exact contraction and real analytic variational derivatives b_s=∂δβ_s; Trace(18),(19) prove b_s≈1 and b∞ exists. Best stated tail O(Z_s^-1) is far larger than β_s^-1. Running(3) controls leading interval slope, errors C+C Σ S_{x_j}^-1. Here is an explicit countermodel showing these hypotheses cannot force a relative g² tangent coefficient. It is not an alternative actual lattice construction.

At each finite depth let α_j=d_j/(4r_{j+1}) and the trial analytic correction be

    Δ_j(z_{j+1},…,z_N)=α_j(z_{j+1}−c_{j+1}).                 (2)

Real on real inputs, holomorphic in full disks, depends only on later arguments, |Δ_j|≤3d_j/4 and max-norm Lipschitz contribution α_j smaller than d_j/r_{j+1}. Keep original stationary centers. Equations Trajectory(4) reduce with y_j=β_j−c_j to

    y_{j+1}−y_j=α_j y_{j+1}, y_0=δ,
    y_j=δ ∏_{k<j}(1−α_k)^−1.

They satisfy contraction/band/differentiability guarantees, even |y_j|≤C|δ| on the reference interval. Same stationary one-loop slope with bounded additive correction, so satisfy weaker Running(3). Cutoff and derivative give exactly

    b_q/b∞=∏_{j≥q}(1−α_j),
    1−b_q/b∞=Σ_{j≥q}α_j [1+o(1)].                         (3)

Second follows since α_j≥0 summable and log product =−Σ α_j+O(Σ α_j²). For j∈[q,2q], x_j comparable x_q and S_{x_j}/S_{x_q}→1 uniformly since log S=(loglog x)^2 varies by o(1) under bounded multiplicative x-change. Hence Σ_{j≥q}α_j ≥ c Z_q^30/S_q. More precisely integral comparison with v=loglog x gives tail proportional to exp(31v−v²)/(2v−31); no precise constant needed. It decays more slowly than every positive inverse power of x_q; (3) is NOT 1+O(β_q^-1). Negating (2) gives opposite sign with same bounds. Direct falsification of inference from current analytic/leading-running hypotheses, not counterexample to physical theorem or microscopic measure. Need more precise actual scalar response of A_j in (1).

Even an imposed 2-loop log-log VALUE slope with bounded additive remainder does not address this: add δ-independent increment B1 log L/c_j to (2) (still small in original d_j envelope). y_j then grows by desired logarithm plus bounded corrections, whereas differentiating reproduces (3) exactly. Actual variational estimate must control coupling dependence, not merely fit log-log trend at one reference δ.

## 3. What pinned two-loop and finite-order notes and donor actually prove

- Running §1 transfers gauge ONE-loop part of November Proposition122.1, using half-logdet minus ghost Hessian with cut shells, stationary precision, cancellation of endpoint responses. Telescopes bounded H_j endpoints for one-loop slope. Matter screening gives complementary one-Majorana part. Stationary m_j independent δ.
- Order running ba6bc61899545c7db2ba84f64bdcf0d81f561da5 §§2–4(3)–(6) proves actual marked degree-two bilinear/axial comparison with log λ and local wave remainders. R_j explicitly POSITIVE-degree unmarked difference; needed scalar residual Hessian not in estimate. Normalization 6b5b14e9c0e6589d5c0e25181db3a5b9460f3299 §4(8) retains same Δ_j≤C/S and states no absolute summability of undivided Δ_j. Increasing fixed smearing order alone does not pay missing two-loop gauge response.
- overlap_thermal_two_loop_force_dec20.md a5dabc0e…, overlap_thermal_two_loop_tilt_dec20.md be79c403…, overlap_vacuum_first_mark_two_loop_dec21.md 609035e4…, overlap_two_loop_normalization_handoff_dec23.md 3638f1a4… concern finite-colour continuum constant-Cartan thermal holonomy comparators and terminal measures, explicitly not actual local fitted 4D gauge Hessian of massless all-axis-AP theory. Finite q_g momentum response cannot be obtained from constant holonomy potential.
- overlap_two_loop_chiral_budget_dec20.md 190e3d7e… derives canonical two-loop trajectory with bounded remainder and explicitly assumes separate canonical-to-bare matching. Its conditional candidate β_N=(3/π²)log N+(1/π²)loglog N+β_*+O((1+loglog N)/log N) is not proved actual Δ_j(β) or δ derivative.
- November donor exact PDF archive6ca21d98b4022263fd7f2a3de5b5913b8495ee02 SHA256 1b010c933d7fa42ac693b6f3fba27ff1a7b9e32564d811ba5f66e10c814fac24, pp991–994 Proposition122.1 proves one-loop measured slope on SU5 chiral histories; Part V summary p1144 explicitly calls it one-loop. Part III §65.3 gives measured all-order asymptotic comparison after requisite pure-YM bounded-ratio-window PT theorem, not this adjoint-overlap construction. §79 p665 explicitly states the spacing-subtraction argument alone does not calculate a numerical two-loop coefficient; Proposition79.2 p666 pure-YM trace relation is formal at all orders, dependent on earlier PT matching. Useful model of proof organization, not actual two-loop adjoint-overlap result.
- Independent 944scope latest matched Pole/full reader shape obtains o(g²) linear weak response (x^-5/4); error still larger than β^-2, no fitted Δ_j or next H_F increments. Harmonic axial primitive channel sign not sign of total physical coefficient.

## 4. Exact weaker target: allow finite endpoint terms to telescope

No need to force finite-q_g fitted increment's per-step coefficient to canonical log separately. Sufficient to establish on actual analytic restart family

    Δ_j = B1 log L / β_j + P_{j+1}−P_j + R_j,              (4)

where P_j exact finite gauge response endpoint (including finite q_g, metric, convolution, wave and subtraction choices as appropriate), uniform holomorphic sup|P_j|=O(β_j^-1) on restarted disk of size r_j/4, and Σ_{j≥q}|∂δ R_j|=o(β_q^-1). Latter supplied for example by holomorphic remainder O(β_j^-2+ε), ε<1, as in variational note. Allows endpoint terms of different finite coefficient each j; need not just autonomous analytic function of β. Cauchy gives |∂δ P_q|=O(β_q^-2 Z_q^30)=o(β_q^-1) and ∂δ P_j→0. Hence differentiating/telescoping endpoints makes no contribution at relative order β_q^-1, and exact b_q/b∞ expansion of variational note follows. Possible simplification of fit comparison: primitive common scalar log plus small derivative tails, not overly strong pointwise universality of finite probe.

In weak background units U=e^{g_s A}, g_s=β_s^-1/2, extraction (1) means wanted two-loop Δ_j=O(β_s^-1) corresponds to scalar residual two-background-leg coefficient at weak order FOUR, not degree-two marked axial/operator loop just calculated. Need actual covariance on shared gauge/spin sources, inherited scalar degree-four terms, one-loop counterterm reinsertion, wave/determinant scalar response and finite q_g Hessian, with regular mask/rare exceptional bookkeeping. Stationary leading gauge/fermion endpoints already removed, independent δ. Formal continuum two-loop graph integral can determine a target B1 only after these exact comparisons and (4) are proved. This is the concrete remaining supplier for signed NLO trace tangent. Independent H_F order β^-2 profile increment likewise not supplied by present linear Pole comparison.

## 5. Explicit grade-four coefficient and sufficient uniform scalar remainder

November pp176–179 §14.3 classifies the weak grade n−2r of field-degree n carrying β^r, and the checked actual coefficient comparison there treats s-orders one and two: classical cubic/quartic (including chain-rule quartic from the cubic) and unscaled loop quadratic with inherited/Haar terms. The wanted fit Hessian at weak grade four requires, among other terms:

  * (r,n)=(1,6): sixth-degree classical gauge potential, including all induced path/chain-rule terms;
  * (r,n)=(0,4): fourth-degree stationary and occupied one-loop determinant/Haar/noise/physical array terms;
  * (r,n)=(−1,2): true two-loop gauge curvature Hessian;
  * scalar contributions from inherited regular arrays, wave and fit restoration, and complete connected products of the lower weak-grade operands.

To avoid ambiguous diagram multiplicities, take the actual shared Gaussian/tag/exterior law and its formal local exponent V(ζ)=ζ V_1+ζ² V_2+ζ³ V_3+ζ⁴ V_4, with the exact negative-action and positive-correction signs inside each V_i, stationary grade-zero reference removed once. The even exterior products keep their ordered fermion slots and common conditional contractions. The scalar component of the coefficient of ζ⁴ of the connected logarithm is exactly

    C4 = [ E V4
         + Cum(V1,V3) + (1/2)Cum(V2,V2)
         + (1/2)Cum(V1,V1,V2)
         + (1/24)Cum(V1,V1,V1,V1) ]_scalar .               (5)

This is the usual logarithm of the same finite formal expectation, valid for the even exterior algebra after retaining every ordered contraction; taking scalar component comes after cumulants. Separate tag averages of factors would not give (5). The next gauge shift is obtained by the finite sinusoidal two-background-leg reader G_qg/κ_q on the sum of the actual C4 and the explicitly restored lower-grade scalar/wave terms in A_j of (1). In a genuine polynomial weak model grade3 has odd total gauge-variable parity (n parity=n−2r parity); simultaneous sign change of centered Gaussian gauge fluctuations and external background B therefore gives odd dependence on B after integration. Its B² coefficient vanishes. This requires proving the actual model grading and inherited/counterterm parity under the same histories; it is NOT a permission to discard every odd-labeled or flagged term in the original density.

A concrete quantitative sufficient supplier for the analytic variational tail is as follows. Construct a degree≤4 scalar+occupied formal recursion in the actual original history, with the same affine and finite-wave gauge extraction and wave reset, and preserve their zero readings. If the true regular pre-reset and fitted remainder differences e_j obey uniformly on every actual trial complex polydisk

    e_j ≤ ρ e_{j+1} + p_j g_j^5,     ρ<1,                 (6)

where g_j=x_{j+1}^-1/2 and the norm controls the original G_qg Hessian and all fixed required supports, with bare difference O(p_N g_N^5), then e_j≤C p_j g_j^5 by a geometric iteration (the slow variation bound p_k≤C_ε p_j L^{ε(k−j)} absorbs only a fixed fraction of the contraction). The flat-germ Hessian extraction in (1) and Reset (4)–(5) cost at most C(t_j)^−2≤C g_j^-2, using the periodic gauge-away-constant estimate on every regular label and winding support. Consequently the actual gauge coefficient differs from that of the retained scalar polynomial by O(p_j g_j^3) on the complex polydisk. This is holomorphic with fixed tests. Restart Cauchy gives derivative O(p_j x_j^-5/2 Z_j^30), whose tail is x_q^-3/2+o(1)=o(β_q^-1). It pays (2) of the variational note. It remains to evaluate the polynomial two-loop Hessian's log and any holomorphic endpoint decomposition (4), because (6) by itself does not calculate B1.

This statement does not purport to prove (6) from the current bounds. The sharper inherited-array contraction in Spin Gaussian §§5–6 controls a full regular input E in its threshold-scaled norm with scalar/slot zeros, not a grade-four scalar polynomial remainder with its actual shared weak jet. Order Integration §4 explicitly uses a grade Cauchy disk at E=z=0 for the first TWO orders; its higher formal order D/P/R kernel choices do not automatically give the original fixed-history scalar grade-four expansion. To upgrade, one must check the fifth-order weak remainder for every actual scalar primitive and all mixed wave/regular input terms on the same masks, then prove (6) after the precise realized reset and not via a different higher-order fit. High derivatives of the primitive weak jets and the lower-threshold derivative reserve must be sufficient for the norm used in that induction; a formal series alone does not bound them. The analyticity in β with radius r_s is already available, so the missing step is this quantitative scalar jet comparison, not a second invocation of analytic continuation or a replacement of the physical coupling.
