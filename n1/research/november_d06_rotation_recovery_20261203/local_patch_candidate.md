# R108: adversarial finite-edge surgery tube in the physical first retained law

Wilson–Majorana **Issue #300 / PR #303**, input `65d7f950d406fa2a53513eef37990aeceb5b3932`. Human Renko6626; native Dot Astra, no Codex. This is a uniform-in-the-surgery, typical-in-the-center bound on the true signed conditional law, not a claim of spatial decorrelation.

## Exact setup

Use only the strict subpole strip, tiling calendars, seams, beta and two admitted torus families of R107. In the notation of its reviewed original comass proof (source candidate `9ca45876b5a601f11f6b171fece474258b48f2c4`, review `ca4ab13a6ada5c669a9a1e099098df4b4b131a4d`), H is the native positive maximal *undivided* fine comass including gauge weight and divided by the original signed Z(0), of mass h in [1,1+Ce^{-cβ²}]. The signed vacuum is dω=g dH with |g|≤1, g=1 on the original common good fine set Γ, H(Γᶜ)≤Ce^{-c_eβ²}; PR #53 `548321c0d44bf166c895ad11d69bf25978425a54`, critical_mass_subpole_signed_chessboard.md `f2f17d338387bba7ef075c905fcffe116fae9151`. Positive lifted lock W_f as a *new physical denominator* is never used.

Let v be the entire first coarse gauge field. Conditional on full fine U its Haar density is K(v|U)=∏_e exp(βM_e(U)·v_e)/Z_e(U) where |M_e|≤1 for the true 81-path mean and both v_e and w_e are unit quaternions (averaged_compact_block.md `6344e448e447f0f84770451e227539759b0bad19` at `060bbb817a775fdffec43e2393f6dc53f626bba1`). Strict positivity gives everywhere canonical H_v(dU)=K(v|U)dH/h(v), with h(v)=∫K(v|U)dH; write barH(dv)=h(v)dv. Later normalized gauge kernels may be left in conditional integrals and average to one at zero source. Perform *all* original/retained Berezin integrals; at vacuum their signed conditional density divided by h(v) is p(v)=H_v(g), not a pre-Berezin scalar coefficient.

For J=floor(εβ), R any fixed power of β, 0<δ≤1/8 with βδ²/logβ→∞, connect red (chord>δ) coarse faces at anchor max-distance ≤R. The R107 all-cardinality original-comass bound is barH(all in S red)≤R' Q^{|S|}, Q=exp(−c_fβδ²), R'≤1+sp. Animal count ≤F Δ^{2(J−1)}, F=6(N/3)^4, Δ=max(1,6(2R+1)^4) (R107 source above and geometry `f9f8b063a1907f69d3bbea3a09e2e775f8b64194`). Let k≤min(J/12,c_eβ/16).

## One set works for every location and every new boundary value

There exists a measurable set T of complete first coarse fields with barH(Tᶜ)≤Ce^{-cβ²δ²}, also an upper bound for the absolute original vacuum and, up to R107's source price, for original marked numerators. For **every** v∈T, **every** w obtained by editing at most k links at *any* locations, even chosen after observing v:

1. Every red component of w has <J faces. No restriction on the replacement SU(2) elements; there is no factor binom(number of edges,k).
2. H_w(Γᶜ)≤ε_g:=Ce^{-c_eβ²/4}, hence 1−2ε_g≤p(w)≤1. In particular the true coarse signed density at w is strictly positive, in the units h(w), for large β. As a relative vacuum surgery identity, if ρ(w)=h(w)p(w), then
   `|log(ρ(w)/ρ(v))−log(h(w)/h(v))|≤−log(1−2ε_g)`.
   This error does not require bounded exterior oscillation of h itself.

**Proof (sparse geometry).** One unoriented edge is incident to at most six elementary 4D plaquettes. Changing k edges changes redness of at most 6k face labels. If w has a connected J-set S of red faces, then v already had ≥J−6k red labels inside S. Exclude all v with a connected J-set containing ≥J−6k red. The union over S and original subsets of size J−6k has mass ≤R' F Δ^{2(J−1)}2^J Q^{J−6k}. The entropy is O(β logβ), whereas −log Q^{J−6k}≥cβ²δ². This single event protects against all edits; it does not bound multiplying individual unconditional event estimates as though they were independent.

**Proof (physical signed denominator).** Also exclude v with H_v(Γᶜ)>e^{-c_eβ²/2}; by Fubini and positive Markov its barH-mass is ≤Ce^{-c_eβ²/2}. At *every* v,w,
```
D=Σ_e |w_e−v_e|,   exp(−βD) ≤ T_wv(U):=K(w|U)/K(v|U) ≤ exp(βD),
dH_w/dH_v=T_wv/H_v(T_wv) ≤ exp(2βD).
```
The actual edge normalizers cancel at the same fine field. For k edits D≤2k and 4βk≤c_eβ²/4; Fubini was applied only to the central v, not separately to every proposed edit. Since 0≤1−g≤2·1_{Γᶜ}, the vacuum assertion follows. More generally the positivity estimate alone permits edits with total chord D≤c_eβ/8 even if their support is large; the geometric part still needs control of the number of possibly changed red tests. The positive-density comparison is not a claim that the signed or marked law is positive everywhere.

## Uniform true conditional connected sources

Let Z_w(z) denote the full marked *Haar density* divided by Z(0), with w fixed, and Z^Γ_w(z) the same numerator with the source-independent fine Γ cut inserted. In both retain all contact terms, integrate the remaining gauges, and perform all original + retained Berezin integrations. On the R107 admissible stack-source ball τ≤log(5/4) its pointwise estimates are |unmarked-to-marked change|≤e^τ−1 and |marked|≤e^τ in H units. Concretely for decomposable, normed-stack insertions with coefficients b_I one may take τ=sup_history Σ_I |b_I| L_β^{deg I}, L_β as in R107 (bilinear or its finite even-polynomial expansion), all coefficients holomorphic in z, B(0)=0. Complex sources, inhomogeneous sources, seam choices and fixed contact jets retain their actual price. Write A(z)=Z_w(z)/h(w), B(z)=Z^Γ_w(z)/h(w); then
```
 |A(z)−p(w)|≤e^τ−1,   |B(z)−A(z)|≤ε_g e^τ,   |B(0)−A(0)|≤ε_g .
```
For all sufficiently large β these four values at z and 0 lie in |u−1|<1/2. On that convex disk |1/u|≤2; the same branch of the log therefore gives
```
 |[log A(z)−log A(0)]−[log B(z)−log B(0)]| ≤ (9/2) ε_g.
```
The denominators of the two normalized connected functions are their *own actual signed vacua*; on Γ the second is positive at zero. Valid simultaneously on the above surgery tube, for all source phases in the ball. Multivariate Cauchy on contained polydiscs adds ∏ n_i! r_i^{-n_i} for a fixed jet at zero. The island-size cut itself is already true identically at a fixed protected w and does not explain this nontrivial *fine* Γ truncation. This is stable treatment of the singular fine-tail denominator on a mixed retained background, **not** uniform smallness of the response of the surviving conditional connected function to a remote edit.

## Folded patch and scope of the unresolved step

For completeness let m_i be the number of intervals on each side of an embedded clean vertex box translated to [0,m_i], with 2m_i≤M_i−1 on coarse periods M_i. On representatives t=0,…,M_i−1 set f_i(t)=t for t≤m_i, f_i(t)=2m_i−t for m_i<t≤2m_i, and f_i(t)=0 afterwards. Pull back an axial edge at x from f(x): use its forward box edge when the step increases, its inverse oriented from f(x) to the predecessor when decreasing, and the identity when unchanged. In this clean box folding, all pullback links on internal edges agree with the actual internal links. Each coordinate path changes by 0 or ±1 including the seam; a distinct-axis square maps to the same rectangle face up to basepoint conjugation/inversion, or cancels exactly when one axis step collapses. This proves a valid *gauge-only* global small extension if the original internal faces are small; the original prescribed spin seams remain fixed. Arbitrary selected ≤k boundary entries of that extension may now be spliced into actual v∈T and the conclusions above apply. Replacing every exterior edge to realize the entire folded center is generically not a ≤k edit. Doing successive k-edits is not justified: leaving the central good set breaks the next invocation. No decay with distance is contained in exp(2βD). In particular exp(C|I|) surgery at the lifted lock (global_compact_sources_and_surgery.md `e41927593f558cfb36b433cc26692d759b018342`), source region factorization in the same reference (full_source_region_factorization.md `5d4c4f3f28d2c3cd0188ce597b1a449a203c47a9`), and guarded_compact_majorana_atoms.md `0b98b6bfe50643c6ac9a0da5e8afc0cccf0c379d` do not give mixing of the true H_w posterior or replace p(w) in the ratios. Actual cutoff signs and strict positivity on this tube are settled at the stated price; transferring local derivatives to a globally clean reference regardless of an unrestricted rough exterior, and controlling the physical retained-mean covariance / intermediate angular band, remain open. No D06 closure, no H3, no promoted route-map token.

**Checks.** Strict Lean 4.36/Mathlib: six scalar/set-budget implications with printed standard axioms; no formalization of the imported contour theorem or physical model. Standard-library Python checks all 1,024 edge stars on the four-dimensional side-4 torus, 196,608 adaptive toy red-label edits, and 2,500 tilted signed conditional source-log evaluations. Tests illustrate the disintegration and red-witness combinatorics, not a numerical proof of continuum physics.
