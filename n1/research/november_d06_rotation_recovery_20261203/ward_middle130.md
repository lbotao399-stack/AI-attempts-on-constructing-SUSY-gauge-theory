# R130 — pay the spatial pure-gauge Ward currents, extract the exact diagonal increment residue, and exhibit a true cubic zero mode

D06 Issue #300 / evidence PR #303; human operator Renko6626, native Dot Astra mathematical author `r130_ward_middle`, distinct independent AI scope review requested, no Codex. Input `b835013528a4142b43483464586e2182f50dd30b`; frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. Original Wilson–Majorana only, same strict inner subpole, equal even all-AP calendar β=4 log N, per-mass original signed normalization; no tuned mass/volume or hierarchy extrapolation. E14 original Wilson specialization `c0622959cf28b586e86b71bf18abdea4ca146998` (19),(29)–(30), R128 cubic `55de38e35ac8f1ea633fcd4afc45dbee282cc203` (3)–(4), R129 link score `3aa553bd9eeb47eeb166b3c7ba95a1879f79b658` (1)–(3), R127 positive actual Ward criterion `b2632951aa62365ef79267b0f9095ae3464ac8be` (2)–(6). No alteration of any displacement, Gauss projection, regulator or physical source.

**Result.** Fix ν=τ, the actual clock. Let the true pure-gauge current in R129 (3) be `K_{μτ}=T^g_{μτ}+J^new_{μτ}/g²+H^L_{μτ}`. In the odd physical projected single-vector norm of R127, the **complete spatial divergence of this new current** and the **scalar-averaging-difference portion of its temporal diagonal divergence** cost `O(polyβ W^5)` in squared norm. The remaining pure-gauge temporal current is now an exact local combination of signed clover averaging variances, magnetic temporal increments and the Haar trace. Its time derivative, the genuine cubic gauge residue and the one-chord fermionic remainder still require the physical middle estimate. In particular a fixed weak-field SU(2) example has nonzero cubic coefficient in the total periodic gauge cubic, even after the full axis vector-parity projection. This rules out eliminating that cubic by a literal periodic divergence or putting it at quartic order on all fields. It is not a probabilistic counterexample to D06 or a proof that a further *joint* score correction cannot help.

## 1. Which spatial currents actually occur?

Use all the raw curvatures, based transports and ordinary scalar backward differences of R128. Write `a= A_{τi}`, `E_i^+=f_{τi}`, `E_i^-=T_τ^* f_{τi}`, so `a=(E_i^++E_i^-)/2`, `B_{τi}=(E_i^+-E_i^-)/2`. For a spatial i, direct substitution in R129 (1) gives

```
T_i F_{τi}−L_(x,i) = a + (T_i a−T_i^*a)/4 =: Z_i,
J^new_{iτ} = <Z_i,B_{τi}> + Σ_{k spatial}<Z_i,B_{ki}>
              − Σ_{r spatial}<T_i A_{τr}, f_{ir}>.                  (1)
```

The k=i and r=i terms with zero curvature are zero; the r=τ term was identically zero from A_ττ. Haar H^L is diagonal, so absent here. All non-electric factors in the last two groups are bounded fixed-degree polynomials of the original spatial slice t in local spatial frames. The first group has

```
<Z_i,B_{τi}> = (|E_i^+|²−|E_i^-|²)/4
                  + <T_i a−T_i^* a,B_{τi}>/4 .                   (2)
```

The cancellation of the opposite-side unshifted cross terms is exact. In the second term the shifted electric pair lives on the *different stored spatial links* `(x±i,i)` and `(x,i)`, for either temporal side. In local temporal gauge, T_i or T_i^* in this expression is adjoint transport through a spatial link of the held slice t, i.e. fixed-degree matrix coefficients, and never a temporal edge that changes our K or Fock projector. K^g's original T^g_{iτ} is already paid by R117 `2a6604dd1f7e613df28337978b9809bd6a825990`. To include (1), the only new hard case compared with its original roster is the transported pair on fixed distinct edges with a local magnetic coefficient. In particular, there is no generic repeated-edge trace carrying an arbitrary multiplier here. The only repetitions in (2) are the unshifted single-cut f², which have the already-paid constant-coefficient electric and trace terms.

## 2. Actual hard covariance of this extended spatial roster (with real collision products)

Pin R114 `b225da5a1794616ac3e306167d042ed2cbebcaf9` §1, R113 electric `1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b` §§2–3, R117 mixed `04984430350652e782844d89fe668e04fc3ed27d` §§1–3, general anchored theorem `e91501096e72978cbbaed5c09857360d7c7a5d45` §§3–4 (review `615a90896c0123fc50f5932cb826fd5c0d5b7884`), and R115 trace `0e5afed52383c7bb131400646c97d3fc6a538cfc` §3. Use earlier-left original temporal choreography and the exact original spatial C=vFκ=JJ*, X=K^(1/2) C K^(1/2), T=J* K J. These are on the actual pure gauge plus finite Majorana Fock space (only whole contracted observables are physical); a temporal local frame leaves the full one-holonomy AP/Gauss projector at a vacant cut. All-AP spin signs and original source weight unchanged.

In that frame a temporal `E_i^{±,a}` at the lower endpoint of stored link e is `−4(D_later,e^a k_e)/(βk_e)` on its particular cut. This normalization is four times a single clover leaf of R114 (1). Incoming versions use D^R if needed, since a basing spatial transport is a literal local polynomial. As in R117 mixed, D_later k is the earlier-left kernel of −K D, so the first moment source is the kernel of `4 K D/β`. For two such derivative ratios on **distinct** stored links of the same cut their product times K is the kernel of `16 K D_1 D_2/β²`; both signs are positive here after the two earlier-left insertions and the distinct generators commute. No same-link derivative correction may be discarded. In our repeated unshifted terms, the exact actual `β fτi²/4` on a single cut reduces to `4 Σ_a D_a²/β +3 t_e` in marked-kernel notation, `t_e=Tr(hg^-1)/2`, using `D_a² log k=−β t_e/4`. Both it and translated terms have the hard estimates of R114/R115. Pure spatial fixed-degree polynomials have the R113 magnetic hard estimate `40454a5892db045878ed0ca5d14e2d136bc2d4a9`.

All remaining terms in (1)–(2) thus insert exactly, with their overall literal real coefficients, finite linear sums of central densities

```
S_x = D_{L,x} M_x C D_{R,x},   [length D_L + length D_R ≤2],       (3)
```

between the two exterior unmodified K factors. Here D_L is the ordered product for the past cut and D_R for the future cut, M is a scalar gauge multiplication polynomial on the held slice (including spatial adjoint base coefficients) with bounded fixed-degree/finite local support, and products with zero derivatives are allowed. A coefficient may depend on a link differentiated by its own word; composition in (3) is essential. All factors and color contractions are exactly the ones in (1)–(2), no modified marginal for S. We may take real/imaginary Hermitian parts of `h=J^-1 S J^{-*}` for real spatial profiles and then use the literal time-reflected projection, which maps S to S* with the corresponding exchanged/adjoint ordered derivatives. Coherent sewing of pure gauge path marks is precisely this adjunction (R111/R117), and the complete color-contracted S is invariant before evaluating physical vectors.

For clarity the appropriate actual raw operator is obtained *without* applying inverse K to any untruncated rational multiplier:

```
V_x = D_L M (C D_R C^-1),      S=V C,
C D_a C^-1 = D_a − ((D_a C)_mult) C^-1 .                        (4)
```

The second identity is the ordinary differential product rule. Iterate it for the ordered word D_R, normal-order with D_L and M, and use the actual logarithmic derivative `((D_a C)_mult)C^-1=(D_a log v)I + ((D_a Fκ)_mult)Fκ^-1`. It is the same R117 §4 finite anchored class, with at most two such factors or their local derivatives, finite CAR degree, a bounded number of attached B^-1 paths for Fκ, and fixed polynomial endpoint factors (M) from (1). The anchors are within a fixed radius; derivatives applied to M are finite-degree. Taking the adjoint left placement exchanges the two word sides and the reflected coefficients; for h or i h anti-symmetric projection use `V/2` or `iV/2` plus its corresponding relative adjoint. Full color contraction retains covariance of the path-length truncations. The R117 class proof bounds actual thermal norms, hard paired-arc self of these Hermitian forms on real profiles, and summable relative commutator rows for growing truncated path words. It also proves a squared residual rate `.7^(2 floor(1.1β))=O(N^-3-δ)`, with fixed derivative-word moments as explicitly allowed for its general class. No bare inverse-electric theorem for a generic rational function is being used. Thus all such ordinary site forms cost `O(polyβ W³)` integrated soft transverse hard self, uniformly on fixed hard clock regions, *including the squared residual by full spatial Parseval*. Need still compare to the real literal two-source histories.

**Own products and overlapping clocks.** At time centers with disjoint supports in time the ordinary insertion is exact chronological source sewing. At adjacent centers and spatially disjoint enlarged raw supports, the shared electric cut, if any, has derivatives on mutually disjoint sets of stored links. Their marked-kernel ratios multiply exactly to the joint ordered derivative of the product K; derivatives assigned to the opposite endpoint of that cut commute through K (centrality). The other slices keep their own M and their actual C in order. No derivative of one mark acts on the other raw spatial M at such disjoint supports. Consequently the ordinary product at adjacent clock centers matches the literal history there, with the actual signs of each reflected projection.

At the same clock center with disjoint enlarged raw supports, (3) gives the true simultaneous density `D_{L,x} D_{L,y} M_x M_y C D_{R,y} D_{R,x}`. Define on the common smooth physical core (only complete products invariant)

```
a_x=J^-1 D_{L,x} M_x J,     b_x=J* D_{R,x} J^{-*}.
```

The single h_x=a_x b_x and joint relative form is a_x a_y b_y b_x. Raw same-side operators at the two anchors commute, so their a's commute and their b's commute, while mixed [b_x,a_y] can be nonzero. Thus the difference of ordinary product from literal joint is `a_x[b_x,a_y]b_y`. This matches also zero-word sides, same-side products, and the reflected placements. Normal-order the fixed differential words: after conjugation by J or J^{-*}, each derivative is a raw angular generator plus the true local relative Fock multiplier R113 (§2), including its adjoint/inverse version. For disjoint separated raw supports the commutator leaves only far derivative coefficients and far commutators of even localized Fock operators. Every fixed additional derivative of a far coefficient has exponentially small sup norm and remaining derivatives stay on the union of the two fixed supports. Thus `a_x[b_x,a_y]b_y` has exponentially small coefficients after normal ordering and total fixed derivative order ≤4 (or trivially bound by that order; far coefficients cannot produce new derivatives at arbitrary anchors). R113 true site Casimir moments of all fixed orders bound the quadratic-form expectation by `polyβ exp(-c d(x,y))` via norm Cauchy–Schwarz; no trace swap of a single colored operator. This argument retains all literal even reflected contacts, not a signed mixed Gram. At overlapping raw supports the original finite-degree gauge history mark is uniformly bounded by polyβ on the compact variables, so its own literal two-mark product costs polyβ with R78 original normalized signed TV. Ordinary site products use fixed-derivative thermal norm Cauchy–Schwarz and positive spectral AM–GM at distinct times; only finitely many overlapping offsets occur. These comparisons give an absolutely summable difference at clock lags 0,±1 for the complete projected roster. They also permit the real sine/cosine modes and absolute mixed terms from the original paired arcs in R117. Single-source means match; the odd projection has exactly zero mean. The trace term's contacts are separately handled by R115, and combined with all other pure-gauge literal bounded real history marks by R78 actual gauge covariance PSD (superpolynomial TV discrepancy even after polynomial-volume Fourier sums), as in R117 gauge_complete §3; this does not assert RP for the comparator. Thus each new actual K_{iτ} projected odd about the site t has the true hard estimate on its *full literal self* at every hard clock bin:

```
N^-3 Σ_{p∈K_W}|H_{K_{iτ}^-,K_{iτ}^-}(u,p)| ≤ polyβ W³.          (5)
```

We applied (3) only to fixed stencils with at most two cut ratios and the specific repetition in (2); the conclusion is not a general multi-slice polynomial source theorem. In particular the magnetic temporal cross terms of the temporal diagonal are not included in (5).

## 3. Pay the entire spatial divergence in the same physical middle norm

Project the R129 equality into the true τ-odd site representation of the original V (as already allowed there). For spatial i the projector commutes with the ordinary scalar spatial difference. Individual K_{iτ}^-(x) now means `(K_{iτ}(x)−reflection_about_t K_{iτ}(x))/2` (not just reversing a clover without its transport). This is a real bounded gauge-history source enclosed by symmetric fixed cuts; the physical centered slab is skew-adjoint. For the full self its positive comparator yields `F=H+M≥0` at every mode with `M=polyβ` uniform, costing O(polyβ W³) on the soft spatial cube. Its reflection-odd separated real clock coefficient is negative, with both actual arcs retained. Therefore the exact R126 hard-to-soft absorption (`clock126.md` §§2,4, `f526a89450acc68b9835e4c926135eed6ffd2a45` and independently audited `da0333109066c57a6cc59b244048b36f0c1c8354`) applies with budget polyβ W³ from (5). It gives the entire actual strict DC weight on bounded h≤H0, including a separate tie bound, not just h~W. On original common-pad eigenpairs multiply by the exact spatial difference `1−e^-ip_i` and by the bounded common H-cell factors (time factor bounded on h≤H0, actual seam preserved). The positive weighted R127 kernel `K_W(h)≤C W²/(W²+h²)≤C` is the same reference for each source. Triangle in this *one* eigenentry norm gives

```
||Σ_{i spatial} Δ_i^- K_{iτ}^-||_(R127,K_W)^2 ≤ polyβ W^5.       (6)
```

This is smaller than the requested partial benchmark `polyβ W²B0`, B0=W³+W N^-γ, with γ the unchanged R126 exponent. It is an actual bound inside the true retained middle for the entire spatial pure-gauge current of R129. No suppression of other remainder terms or cancellation with their cross covariance follows. The original complete reverse shear already had the weaker (partial) B0 cost; (6) pays a different current in the joint score representation with the full W³ spatial source cost. There is no claim about unsmeared high h or an inverse half-cell factor.

## 4. Temporal diagonal: exact clover-variance form and payment of explicit scalar averages

For μ=τ, T_τ F_ττ=L_(x,τ)=0. Use antisymmetry and T_τ A_{τi}=(T_τ f_{τi}+f_{τi})/2 to simplify (1) of R129 exactly:

```
J^new_{ττ} = − ½ Σ_i |f_{τi}|² + ½ Σ_{i<j spatial} <f_{ij},T_τ f_{ij}>.    (7)
```

Every electric cross term cancels, retaining the actual transport in the magnetic cross. For any ordered pair `r,s` put (u_{rs}=|f_{rs}|^2), scalar averages (a_r^-=(I+τ_r^-)/2), (a_r^+=(I+τ_r^+)/2) (not transports), and

```
v_rs = ¼ [a_s^- |f_rs−T_r^* f_rs|² + |A_rs−T_s^* A_rs|²] ≥0.
```

Since actual adjoint shifts are isometric on the paired fiber (with their original gauge basing), the parallelogram identity twice gives `|F_rs|²=a_s^- a_r^- u_rs−v_rs` pointwise, no smoothness. Also `<f_rs,Tτ f_rs>=aτ^+ u_rs−|f_rs−Tτ f_rs|²/2`. Use original T^g_(ττ)=`g^-2 aτ^+ [Σ_i |Fτi|²−Σ_{i<j spatial}|Fij|²]/2` from E14 (19),(29) (the collar coefficient absent in original Wilson). Therefore the exact unchanged diagonal pure-gauge current is

```
K_{ττ}=g^-2 (Dτ+Rτ) + H^L_{ττ},
Dτ=½ Σ_i (aτ^+ ai^- aτ^- − I)uτi
        + ½ Σ_{i<j spatial} aτ^+ (I−aj^- ai^-)uij,
Rτ= − ½ Σ_i aτ^+ vτi
        + ½ Σ_{i<j spatial} aτ^+ v_ij − ¼ Σ_{i<j spatial}|fij−Tτ fij|².  (8)
```

In particular (R_τ) contains differences of **actual compact field strengths**, not differences of already gauge-summed observables. (H^L_{ττ}=(3/8)Σ_i a_i^-\operatorname{Tr} P_{τi}) is the exact R129 Haar term. Neither signs of Rτ nor of its connected covariances are presumed positive.

The scalar-average class is now paid. Each (g^{-2}u_{τi}) is the already-covered single-cut electric f² plus true repeated trace of §2, centered about its midpoint, even in time reflection. (g^{-2}u_{ij}) is the actual magnetic plaquette norm at a slice, even in time. R127 §1 hard-pivot argument (the input is just their true even separated positive arc and individual hard estimate on the same K_W; fixed actual overlap contacts can have arbitrary transverse coefficients) gives on every bounded h≤H0 their original intrinsic strict `∫_{K_W} h² dD_{g^-2 u} ≤ polyβ W³`. The same argument works with the fixed padded width appropriate to a cut/slice rather than T_ττ; relabel to the common even/odd half-centered comparison using ordinary shifts with bounded factors on h≤H0, not an inverse electric shift. The exact scalar operator (a_τ^+a_τ^- -I=(τ_τ^++τ_τ^--2)/4) has bounded-h spectral magnitude O(h²); (a_i^- -I=−Δ_i^-/2) has Fourier magnitude O(W). Thus

```
aτ^+ ai^- aτ^-−I = (aτ^+ aτ^-−I)+aτ^+aτ^-(ai^-−I),
I−aj^- ai^-=(I−aj^-)+aj^-(I−ai^-).
```

Besides the external Δτ^- (magnitude O(h) on bounded h), each term contains either one extra spatial multiplier O(W) or one extra temporal multiplier O(h²). Uniformly on h≤H0, `K_W(h) h^4 ≤ C_H0 W²` because `K_W(h)≤C W²/(W²+h²)`. For an additional spatial difference use K_W≤C. Apply the stated positive oscillator estimate to each u, one finite triangle, and include its time-reflection partner (identical even cut/site source with exact translated anchor) as required by R129:

```
||P_odd Δτ^- (g^-2 Dτ)||_(R127,K_W)^2 ≤ polyβ W^5 .               (9)
```

Here the temporal diagonal term is projected as a **whole backward difference** (equivalently reflect the bond-centered current and take its even part before its difference). Reflection is not used to replace an uncentered Rτ by itself. The actual weighted norm of `P_odd [Δτ^- (g^-2 Rτ+H^L) + Cτ/(2g²) + V^{f,rem}_τ]` is the remaining target. By (6),(9) and the same physical zero score of R129, the R127 equivalence to order O(polyβ W² B0) remains valid with precisely this reduced residual. No positivity of one-term signed physical product; all estimates are upper on the true positive eigenpair reference region and finite triangle. This does not bound the remaining scalar/variance time transfer by hard positivity alone.

## 5. A nonzero genuine cubic gauge zero mode at arbitrarily weak fields

The gauge cubic Cτ in R128 (3) cannot itself be converted into a periodic ordinary divergence, even after full axis vector-parity projection. This is a finite all-field structural obstruction, independently of measure or thermodynamic scaling. Choose clock τ=0, periodic N⁴ lattice N≥4; set all links to I except the following three, using unit quaternions and coordinates starting at 0:

| Link lower vertex | Direction | Vector v in rational unit quaternion U_v(t) |
|---|---:|---|
| (0,1,0,1) | 3 | (0,0,1) |
| (1,0,0,1) | 1 | (0,1,0) |
| (0,0,0,1) | 0 | (1,0,0) |

Use (U_v(t)=(1-t^2|v|^2,2tv)/(1+t^2|v|^2)). These are actual SU(2) fields analytic near zero for real t, not independently chosen plaquettes. Use the same convention as R128 `<X,Y>=−2Tr(XY)=4 X_vec·Y_vec` for imaginary quaternions. From R128 (4) and periodic telescoping of its explicit term, `Σ_x Cτ(x)=2 Σ_{x,k,r} <f_{kr}(x), D_k A_{τr}(x)>`. Expanding the literal path polynomials to degree two (f and D A both have no constant, so this determines the true degree-three coefficient of their product), the signed coefficient is **+32**, and the coefficient of degree zero, one and two of C itself vanish by the actual cubic chord bound from R128. In the checker we also expand the actual right side of R128 (3) independently, including both commutators and the genuine ordered cube Bianchi sum, and verify its equality to the local identity (4), not merely a nonzero one-site witness. Under reflecting any subset of axes, the actual global degree-three coefficient is −32 if axis τ=0 is reflected and +32 otherwise; the projection with vector signs thus retains +32. For the unreflected field the only nonzero table entry in the cubic coefficient of the sum of <f,D A> is (x,k,r)=((0,0,0,1),3,1), value 16. Indeed f31 there has first coefficient −2e3, no degree-two coefficient; f01 has first coefficient 2(e1+e2) and degree-two coefficient 4e3, its other A leaf and the translated T3 A leaf are identity-field jets. Thus D3 A has degree-two coefficient −2e3. The inner product contributes 4(−2e3)·(−2e3)=16, and the factor two gives 32. The script checks all other entries vanish in this table. The check runs N=4 and N=6. More generally the stencils in the sum of <f,D A> have link-base extent at most three per coordinate (vertices of one plaquette based at x, x−τ, x+k, or x+k−τ and their transports); each reflected marked cluster has base-coordinate span at most two. On any N≥6 such a stencil cannot meet two distinct periodic clusters, since the separation in at least one coordinate between copies is ≥N−2≥4. Every possible nonzero finite-order jet can therefore be lifted to one copy of the same integer-grid cluster, and its contribution counted once modulo N. N=6 is already unaliased, so the same coefficients hold cofinally. The even N=4 fixture is an extra direct check. All plaquette chords O(t) as t→0. Any finite periodic ordinary divergence sums exactly to zero, and any fixed local term of chord-order≥4 on this fixture sums O(t⁴) at fixed cutoff. The +32 cubic coefficient rules out a general identity of that form for the parity-projected Cτ. For fixed β the physical prefactor β/8 is nonzero and changes no conclusion. It does not bound its actual spectral covariance from below, nor rule out a further joint Haar–Majorana score or ensembles' cancellations. In particular do **not** add a G item or infer that Wilson restoration fails.

## 6. Evidence and limits

Lean `WardMiddle130.lean` checks finite scalar averaging/cancellation/weighted extra multiplier and norm algebra; exact script `verify_ward_middle130.py` uses frozen original source bytes, true rational SU(2) four-axis gauge checks, full temporal diagonal split, actual noncommuting rational link jets for the cubic, and relative noncommuting finite matrices. The analytic hard extension uses the previously reviewed exact source class, genuine time reflection and genuine transfer weights, not an end-to-end Lean formalization. No D06 acceptance, credit or score change. This is a genuine payment of two identifiable terms of the reduced original physical weighted norm and an explicit smaller residual; next prove physical propagation/smallness of the increment-square diagonal/Haar term and the cubic/one-Wick residual, or find a further genuine joint score identity, not simply a difference rewriting.

Author replay on native Dot cloud: `python -I -B r130_research/verify_ward_middle130.py` exited 0 (972 spatial identities, 972 shifted edge distinctness checks, 324 temporal diagonal identities, 5184 transported Jensen identities, 729 exact rational extra-weight tests, 34 actual SU(2) weak-field jet/axis parity tests, 40 relative two-sided placement tests; invokes pinned original R128 checks too). `lake env lean -t0 -DwarningAsError=true /absolute/r130_research/WardMiddle130.lean` with installed Lean 4.36/mathlib exited 0 for seven finite declarations; printed axioms only propext/Classical.choice/Quot.sound, no sorryAx, no warnings. Distinct AI mathematical review is still separate.
