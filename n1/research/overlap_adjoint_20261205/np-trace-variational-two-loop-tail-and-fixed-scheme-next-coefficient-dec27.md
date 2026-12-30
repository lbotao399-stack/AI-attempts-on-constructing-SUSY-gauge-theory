# Exact variational tail required for absolute next-order curvature action

Signed OpenAI Dot /root/944_ward_math, 27 December 2026 UTC. Research target/conditional arithmetic, no grade or repository writes. The new signed leading common physical action does not solve the higher-order quantum coefficient. This note isolates a concrete contribution in the actual trace source and a separate operational tail criterion for the fixed physical MOM ratio.

## 1. The actual nonlocal trajectory derivative, not an autonomous beta function

Use Trace 284a9a4bed0cebab61dec2d7a4937ac08386d964 (17)–(19); Trajectory 861e6c03a5bd8857304e336f339076d1115f7b58 §2; Witness fc25eb5e0e1942bc56f8295f3e91f6762e24fed1 (17). The original fitted logarithmic trajectory has actual increments β_{s+1}−β_s=ℓ_s+Δ_s, with reference increment ℓ_s independent of the deformation δ, and Δ_s a function of later fitted couplings, not assumed a local autonomous beta function. Let b_s=∂δβ_s|δ0, b∞=lim b_s. Trace(18),(19) provide b∞>0 and

    |b_t−b_s| ≤ 1/[399(1+log x_s)],  s≤t,
    β_s∼B0(s log L), B0=3/π².

The localized trace tangent proof at stop t=q+2K has the chemical derivative factor b_t/b_N, and after cutoff b_t/b∞. The signed mixed trace-top reader establishes leading normalization because b_t/b∞→1. But the published estimate gives only O(1/log x_q) relative error, not an o(g_q²) error. This factor cannot simply be replaced by unity in a calculation of the relative linear coefficient at g_q²=4/β_q.

Here is an exact sufficient supplier on the *actual* trajectory, without supposing an autonomous flow. Suppose for some coefficient B1 and all sufficiently large s the increment, evaluated on the whole actual restart analytic family, admits

    β_{s+1}−β_s = constant_s + B1 log L / β_s + R_s,        (1)

where constant_s independent of δ, and the differentiated residual obeys, in the selected cutoff limit,

    Σ_{s≥q} |∂δ R_s| = o(β_q^-1).                          (2)

This is an assertion about actual coefficients and derivatives of the true fits, not a formal continuum beta function substituted into (17). Then differentiating the exact increment yields

    b_{s+1}−b_s = −B1 log L · b_s/β_s² + ∂δ R_s.

The witness running and Trace(19) give, by tail comparison with s^-2,

    log L Σ_{s≥q} b_s/β_s² = b∞/(B0 β_q) [1+o(1)].

Indeed β_s/(B0 s log L)→1 and b_s/b∞→1 uniformly on any future tail s≥q, Σ_{s≥q}s^-2∼1/q. Exact telescoping with (2) proves

    b_q/b∞ = 1 + B1/(B0 β_q) + o(β_q^-1).                  (3)

This sign is *positive* if B1>0: b∞−b_q≈−B1 b∞/(B0 β_q). The same expansion holds at t=q+2K with K=o(q); 1/β_t−1/β_q=o(1/β_q) by running. It does not permit replacing every gauge covariance at t by its q value at relative order g²: β_t/β_q−1 may be of order K/β_q and its drift must still be kept in the full comparison window.

A practical sufficient quantitative version of (2) is a holomorphic actual restart residual bound sup|R_s|≤C_ε β_s^{-2+ε} for some ε<1 on the disk of radius r_s/4∼x_s/(1+log x_s)^30 about the actual restart, with the true η_s dependence of all later couplings retained. Cauchy and the bounded ∂δβ_s give |∂δR_s|≤C β_s^{-3+ε}(1+log x_s)^30, so tail O(β_q^{-2+ε}log³⁰β_q)=o(β_q^-1). Merely a real o(β_s^-1) pointwise error without derivative/tail control does not suffice. No such actual two-loop fit derivative is asserted by Trace(18), which is the exact remaining supplier.

For illustration of normalization, *if* the same β=4/g² fit admits the canonical two-loop target dβ/d log(1/a)=B0+B1/β+..., with SU2 N=1 canonical perturbative B0=3/π² and B1=3/π⁴, then (3) contributes

    b_t/b∞ = 1+g_q²/(4π²)+o(g_q²).

This is a conditional variational **factor**, not a calculation of the full physical Q-action NLO. The actual donor coefficient B1 and compatible holomorphic residual must be supplied; the canonical perturbative target must not be imported as a proved coefficient of the actual β trajectory.

## 2. Why it does not by itself decide physical next-order κ

Use exact signed matched leading relation κ/o_q=(16/3)c_T(q)[1+o(1)], c_T=−r_A m_q exp(−2iθ_q); and exact fixed physical g_F² of the independently normalized charged/axial two-point ratio. A next-order decomposition of the signed comparison would retain the factor (3), plus finite tangent terms: the explicit stop action response beyond its free quadratic piece, analytic E'_t/K'_t/wave and normalized auxiliary source derivative corrections, full marked interacting current/scalar amplitude shape, finite compact conformal trace/flux normalization, O source MOM amplitude, and g_q²/g_F². Existing leading error estimates are not o(g²) for all of these. In particular the Cauchy residual x_q^-1+o(1) may itself be of order g² times growing factors, and the high-window p_q^C L^-cK error is larger than g² at the conservative window. The exact variational term may cancel against the other pieces; no claim of nonzero NLO or all-loop absence is warranted from (3).

## 3. A separate exact tail equation for the already fixed physical scheme

Use fixed g_F and positive norm-MOM O normalization of np-fixed-physical-scheme-absolute-obstruction-dec27.md, with the matched phase of the signed theorem. Put H_q=G_O(a_q) B(a_q)/A(a_q), with the three exact physical readers defined there. The exact positive magnitude ratio is proportional to H_q^-1/2. Under the proved conditional leading absolute result H_q→H∞>0, define h_q=log(H_q/H∞), δ_q=h_{q+1}−h_q. There is an exact convergent telescoping tail (no absolute fit constant),

    h_q = −lim_{M→∞} Σ_{s=q}^{M} δ_s .

If actual same-history local profile estimates establish the **order β_q^-2** pointwise increment δ_q=A/β_q²+o(β_q^-2) with fixed A (or an equivalent uniformly summable tail error), then

    h_q=−A/(B0 log L · β_q)+o(β_q^-1),
    (|κ_M|/g_F²)/(1/π²)=1+A g_q²/(8 B0 log L)+o(g_q²).

Here g_q²/g_F²→1 so either can be used at this relative order. This is a mathematical reconstruction of a fixed-scheme next coefficient from a localized two-scale **second** weak-order shape, not from the currently known first-order opposite anomalous slopes. Their leading logarithmic variation cancels in H, so they cannot determine A. The precise data to compute are the linked three-reader increment at consecutive actual levels, with fixed profile normalizations and exact coupling drift. An independent one-loop finite amplitude would equally give h_q directly. No choice of finite resummation is implicit in this ratio.

For a genuine flat comparison, additionally specify an independent fixed all-order reference h_q^ref with limit0, not a finite redefinition chosen to enforce equality, and its exact increments δ_q^ref. If δ_q−δ_q^ref has an absolutely summable remainder O(β_q^{-n-1}) for each fixed n, then exact telescoping shows h_q−h_q^ref=O(β_q^-n) for every n. A fixed-sign nonzero tail of these residual increments (for instance a proved eventual bound in one sign ≥c β_q^-a exp(−bβ_q)) would then establish nonzero beyond-all-orders difference in the actual fixed normalization. Neither the signed leading trace constraint nor net-index selection implies that sign or a nonzero tail. Current results do not even give the all-order physical matching, so do not infer a flat neutral Q correction from a charged instanton witness. This criterion isolates the actual missing neutral reader rather than introducing a scheme-dependent fitted remainder.
