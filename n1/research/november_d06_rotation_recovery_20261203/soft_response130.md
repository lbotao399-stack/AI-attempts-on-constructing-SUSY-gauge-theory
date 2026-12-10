# R130 — the actual mass score has an exactly inert collar band; use source-facing strips and a conditional likelihood derivative

D06 Issue #300 / evidence PR #303, original Wilson–Majorana only. Operator Renko6626, native Dot Astra mathematical lane, no Codex. Input PR head `b835013528a4142b43483464586e2182f50dd30b`; frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. The same original signed, strict inner subpole, equal-even all-AP, beta=4 log N, W~a, W>=2pi/N, fixed-selected or per-mass centered joint calendar. No score, new G, tuned trajectory, D10 or D06 closure.

**Actual result and limitation.** The source facing part of each of R127's two thick held collars suffices for its *exact normalized* propagated physical mass score. The central and outer-facing bands are redundant for this prediction even though their gauge-invariant holonomies and their determinant contributions fluctuate. In particular, there is a valid packing in R129 whose normalized response S_j is **identically zero** whenever e_j>0. If e_j>=c W² on a surviving subsequence, that very packing still makes N^(3-o(1)) honest mesoscopic re-pairings with high source-square input probability. This zero-response identity holds on the actual compact gated Wilson representative and the actual four-run mark, not an artificial countermodel, and does not require a surviving branch to exist. It refutes an inference from the R129 number of changes alone; it does not obstruct the Wilson route. For genuinely source-facing edits we give a coarser marginal redraw which costs at least the full-law redraw and an exact lower-response criterion in terms of a normalized conditional covariance with the *complete original finite action likelihood ratio*, including all compressed determinant words and gates.

## 1. Geometry of the actual source-facing substrip

Pinned inputs: R78 `compressed_gibbs_heatbath.md` 69cec95f49d52927e6a12e564e7cd27e2de68d43 §§1–2 (positive normalized compact entire log and complete local mark read), R127 `soft127.md` 8befc7180a636b7208879086355386cc75bf18de §§1–2 (actual four runs, both physical thermal arcs, once-gated score), R127 `soft_overlap_crossreview127.md` a6479e6130330aaf3042ef60c235efa9e580819b §1 (midpoints and exact free-arc factorization), R129 `soft_residual129.md` 9d4a1e644a99172f09ed3ad5409f061b3d03c0c6 §§1–3 and independent `soft_residual_review129.md` 16b22108b7d6e197ff56b4c8d89399f65dfd270e (actual rank price, source-tilted good bricks and conditional product redraw). R129 source profile form on real mass curves `slice_form129.md` 9aac4b2aeffd623a8d4f6cee8255ec06244d7d37 is referenced only to identify why a direct fieldwise source Hessian does not pay the marginal response.

Use actual doubled midpoint circle of length 2N, labels spatial stored links 2t, temporal stored links 2t+1; complete local density factors include every compressed site-trace and every Wilson plaquette weight and strict gate separately. Let D>=2 be an integer upper bound on their maximal doubled-time read diameter, meaning that the entire read fits in a contiguous cyclic interval of D+1 integer labels. Enlarging for offsets is allowed. On the R127 collar calendar H is chosen at least twice the largest *fine* temporal diameter plus read radius and margin, so D<=H, and D=O(beta² log beta). If convenient use the same conservative bound on all real profiles in the compact curve. This is a support bound, not an assertion of range of an inverse. No read around the whole torus for late N. All mark reads of F are in the unheld inner arc I_j, far from the two collars; all G reads are in the unheld outer arc O_j. Both free arcs are much longer than 2H.

Lift the two collar midpoint centers to odd doubled labels `l=2 l_j, r=2 r_j` with the F arc between them in increasing order (then reduce mod 2N). Original held labels

```
  A_left=[l−2H,l+2H], A_right=[r−2H,r+2H],
  I_j=(l+2H,r−2H), O_j=(r+2H,l−2H+2N)
```

are understood as integer labels. At each component retain the D inner-facing labels and the D outer-facing labels separately:

```
  B_left=[l+2H−D+1,l+2H], B_right=[r−2H,r−2H+D−1];
  C_left=[l−2H,l−2H+D−1], C_right=[r+2H−D+1,r+2H].
```

B_j,C_j denote complete link rosters at those labels. They are disjoint; the remaining central dead region has 4H+1−2D labels per component. Any complete term touching I_j reads held links only in B_j. Indeed on either boundary the first unheld label is one beyond the collar endpoint facing I_j, so a held label within the allowed D lies within those D held labels. A short support cannot wrap around another long free arc to evade this statement. Exactly the same geometry holds at a temporal or spatial AP seam: stored temporal reversed links retain their odd midpoint labels, and seam signs do not enlarge the read.

The R78 product density relative to link Haar, with one positivity gate conditioned as in R127, factorizes at fixed Y_j into

```
  w(U)=w_I(U_I;B_j) w_O(U_O;C_j) w_Y(Y_j).
```

Every factor meeting unheld I belongs in w_I, every factor meeting unheld O in w_O, and held-only factors in w_Y. There may be many-link factors crossing each held/unheld boundary, but no factor meeting both unheld arcs. Hard-gate support and normalizers are used only almost surely under the actual marginal. For the actual packet F (which reads only unheld I_j, no artificial collar score),

```
  f_j(Y_j) = E_+[F|Y_j] = ∫ F w_I / ∫ w_I = E_+[F|B_j].     (1)
```

The integral over the actual inner links in the numerator is at the fixed B_j and observed mass. Neither w_Y nor any factor of the outer integration remains. Centering in F is a fixed scalar at the given mass; it does not change the read. Equation (1) holds for the complete complex two-quadrature score or each real profile. No false almost-sure version on zero-mass collars is used; mass averages explicitly keep the mass coordinate.

Each D-layer strip pair itself separates the unheld arcs on its two sides: a support meeting free labels on opposite sides must span at least D+1 doubled steps through one of the strips. Put g_j=E_+[F|C_j]. The chain of nested cuts B_j,C_j,B_(j+1) consists of pairwise disjoint held rosters. F and B_j lie on the inner side of C_j, while B_(j+1) lies on the outside. F is on the inner side of B_j. All other variables can now be integrated by the same positive factorization; do not assert conditional independence after quotienting lifts. It follows that

```
 E[f_j|C_j]=g_j;   E[g_j|B_(j+1)]=f_(j+1);
 e_j−e_(j+1)=E|f_j−g_j|²+E|g_j−f_(j+1)|².               (2)
```

In particular we can target a prediction from B_j into C_j, a genuinely disjoint thin pair only O(H) clock distance away, without conditioning on the entire thick next collar. This gives an extra exact nonnegative term in the loss. Symmetry sigma:t↦1−N/2−t (doubled t↦2−N−t) interchanges the left/right components of B_j and of C_j separately, preserving all AP re-storage. Thus both propagated f_j and g_j are odd under their own pair exchange. This thin-strip version does not presume a classification of winding labels for arbitrary parity endpoints. A version with the whole gauge-invariant fundamental registers is sufficient.

## 2. Exact inert edits and the meaningful boundary

Choose R129's matched padded boxes at the **midline** of the two collars or slightly outside it, with every changed physical raw link label disjoint from B_j. Because s+2=o(H), D<=H, such boxes fit with distance >D from both I and O; none can read the other held pairs. Use precisely R129's chart, full determinant rank and gate likelihood bound. Gauges undo to change only raw internal links. Every R129 simultaneous redraw in this packing leaves B_j exactly fixed, so (1) gives

```
   f_j(U')−f_j(U)=0  almost surely;   S_j=0 whenever e_j>0.           (3)
```

The complete raw-field law and the score-square input are unchanged in the proof of (3); the latter is absolutely continuous. This is not a statement that F's physical band is zero. If the band survives and e_j>=cW², all R129 weak-brick and many-flip estimates still apply on this packing, including N^(3-o(1)) genuine changes of gauge-invariant traces. Thus the actual high-rearrangement conclusion is compatible with an *exactly zero* signal response in this valid geometry, without hidden gauge redundancy. Even a determinant path crossing the box does not affect a source conditional mean if its support cannot contain an inner unheld link: it is a held or outer multiplicative factor and cancels.

The same conclusion holds for an arbitrary held-only involution, provided its new observation remains on the actual support and the raw changed links avoid B_j. This eliminates every strategy to prove a positive lower bound on R129 normalized loss **uniformly over the placement** of its packed boxes. Any useful re-pairing must change some B_j coordinates influencing factors meeting the inner unheld integration (not simply place boxes far from Y_(j+1)). If hoping to use the fieldwise sparse Hessian of R129, it cannot supply a direct mixed determinant derivative on the dead band; the exact conditional score is already independent. Source-specific transport through the *active* normalized inner integration is required.

## 3. Marginal redraw, exact odds and observable conditional likelihood response

Take R129 disjoint matched boxes now entirely in B_j with padding and tree gauges retained inside B_j, so that T_i is an involution of the observed B_j roster fixing C_j (not an unconditioned raw-link approximation). One can use a conservative support-depth bound D large enough to contain them; if a chosen box does not touch any actual inner read, it is again inert. D grows on the canonical compression calendar. For an orbit-invariant local good event E_i contained in the observed roster, the R129 complete density ratio at each matching hidden field is

```
 Lambda_i(U) := w(T_i U)/w(U),     exp(−K_s)<=Lambda_i<=exp(K_s)      (4)
```

on the original support and E_i. All gates changed by T_i are then positive in either orientation, all other gates unchanged. The ratio is of actual complete positive compact weights, not of partially truncated action terms and not of a signed Pfaffian; R127 paid the signed comparison once. T_i preserves product Haar; every unheld raw variable is unchanged, and F is also unchanged because its read is disjoint. Off E_i we do not use such a ratio or infer absolute continuity. The complete local rank price (4), not a new partial site-trace rank bound, suffices.

Let A=(B_j,C_j,mass), f(A)=f_j(B_j). Put on E_i

```
  r_i(A)=E_+[Lambda_i|A]=rho_A(T_i A)/rho_A(A),
  c_i(A)=E_+[(F−f(A)) Lambda_i | A].
```

Here rho_A is the true held marginal Haar density; fixed mass can be included as a prior coordinate. To verify the first equality, integrate the full likelihood ratio against the true conditional unheld density, equivalently change variables in the measure under T_i. For the numerator use the same change of variables and F(T_i U)=F(U). Thus on the positive observed orbit

```
  f(T_i A)−f(A)=c_i(A)/r_i(A),             exp(−K_s)<=r_i<=exp(K_s).    (5)
```

For a complex two-quadrature use its complex covariance (conditional F mean, real Lambda) and modulus squared. Equation (5) is a genuine normalized connected inner-source response to a complete physical likelihood edit. It involves the actual source covariance with a local bounded likelihood, not a conditional expectation divided by a rare sector denominator in a signed law. In particular, when editing the dead region as in §2, the same ratio formula with A=Y_j gives c_i=0 exactly.

Now reveal the observed A orbit modulo T_i, with E_i determined, freezing original A outside the good event. This observation contains C_j and the mass; draw two orientations independently from the actual *marginal* conditional law. Conditional toggled-orientation probability starting at A is r_i/(1+r_i). A zero fixed orbit gives difference zero. The resulting mean-square response yields the exact lower test

```
 e_j−||g_j||² >= E Var(f|orbit_i A)
    = (1/2) E[ 1_E_i |c_i(A)|²/(r_i(A)(1+r_i(A))) ]
    >= [exp(−2K_s)/4] E[ 1_E_i |c_i(A)|² ].                 (6)
```

The last inequality uses K_s>=0, r(1+r)<=2 exp(2K_s). This is a source-specific lower bound on the **actual full layer loss** by (2), if the indicated physical covariance can be estimated from below. For a good deterministic batch of k separated boxes use T_A product and Lambda_A product (no action term reads two changed box interiors), K_s replaced by k K_s; integrate full product before normalizing. This does **not** prove independence of its observed sign law after hiding the inner history.

More generally reveal only C_j, the B_j packing orbit, and mass; call this observation P. It may expose fewer good/bad bits than the R129 full-field orbit O, which fixes all hidden fields and freezes bad bits. Since P is O-measurable and contains C_j, exact total variance gives

```
 e_j−e_(j+1) >= e_j−||g_j||²
   >= E Var(f|P)
   = E Var(f|O) + E|E[f|O]−E[f|P]|²
   >= e_j S_j/2 .                                         (7)
```

The middle extra term is a real gain from forgetting hidden physical fields. The corresponding P-redraw of observed orientations need not be a product Bernoulli law; it is the true mixture. It can be lifted to the original compact field by redrawing hidden fields from their actual conditional, so no surrogate marginal is being used. Formula (6) is available with a single good box, even though the true simultaneous marginal law is not factorized. If a full active B_j pair exchange were observable with adequate overlap, oddness would force exact orientation sensitivity: at a fixed orbit under the global sigma exchange of B_j, fixing C_j, let p be the actual orientation probability; then the conditional variance is `4 p(1−p)|f|²`, with |f| fixed on the orbit. No assumption that this entire extensive swap has good support or favorable odds; hard gates can force p=0 or 1. This thin-strip marginal test is weaker than demanding raw full-collar regluing and does not invoke a Markov theorem on reduced adjoints.

In (6), K_s=O(s^5 log beta)=o(beta); hence on a positive fraction of layers it would suffice to prove the actual normalized connected likelihood-derivative square E[1_E_i|c_i|²]/e_j >= W^(1−eta) for any fixed eta>0 (or the analogous batch bound with k K_s=o(beta)). The subpower exp(−2K_s)=W^o(1) only reduces eta slightly. Equations (2),(6) and R127 L≈1/(WH) then pay the physical W³ band via cumulative loss; at selection/per-mass average normalize only after the entire expectation. That covariance lower bound is **not proved** here. One can calculate c_i as a derivative at zero of the **conditional** expectation of Lambda_i under the actual compact profile perturbation generating F. The complete factor ratio itself is independent of that perturbation for sufficiently separated source and edited box reads, by the true range; differentiating only the ratio at a fixed field would give zero and miss the normalization response. No pointwise fieldwise Hessian bound implies a lower bound on this connected conditional derivative.

No new G or score. The source-facing strip is the next relevant geometry; no repeated inert-box packing, no inference from many energetic rearrangements alone. Exact finite check and Lean verify geometric support/cancellation and the variance/normalized likelihood algebra; analytic Wilson factorization and asymptotic scope are not claimed end-to-end Lean verified.

**Execution receipt (native Dot).** Strict Lean 4.36/mathlib, `lake env lean -t0 -DwarningAsError=true SoftResponse130.lean`, exited 0; all 14 displayed declarations report only standard axioms or fewer (no sorryAx). `python -I -B verify_soft_response130.py` exited 0: six immutable pins; 20 actual doubled-clock strip geometries, 160448 admitted complete read windows including wrap, and 544 actual AP midpoint reflection/storage checks; five exact local Gibbs diagnostics (not Wilson simulations), 80 marginal conditional covariance/ratio/price identities, five strict observed-variance gains, 7808 inert bit edits and 20 paired/40 fixed orientation-orbit evaluations. It also replays the exact original noncommuting SU(2)-adjoint spin/color Wilson stencil on a finite 40×2³ all-AP diagnostic torus (7680×7680 realified sparse integer matrix, checked int64 entry/accumulation safety with arbitrary-integer trace totals), 3840 positive genuine plaquette gates, 160 genuine reflected raw-link edits including 8 AP-wrap edges: for the actual finite d=6,r=3 Chebyshev log trace, the mixed action difference between a deep separated odd mass profile and the full reflected edit is exactly zero, but is nonzero on a near profile, so the deep vanishing is not a trivial absence of local determinant dependence. Small-degree diagnostic only; the true growing-calendar geometry and conditional covariance formula are proved analytically above.
