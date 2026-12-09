# R109 — Plant sparse actual Wilson red rims inside a fully specified green collar

Issue **#300** / PR **#303**, task november-d06-rotation-recovery-20261203, Wilson–Majorana, human operator Renko6626. Native Dot GPT-6.2 Astra research. Independent native Astra reviewer r109_sector_review supplied the paired-transport strengthening in §3. No Codex. Input PR head `5d84cfa2cb9689701c67dc49c430bc12807b1154`. Physical claim is only about the first retained gauge sector and the true signed source-normalization radius there, not angular decay. No external mark is dropped from the source algebra. Sparse-red geometry below includes the case where every edge of the red square belongs to a prescribed green neighbor, inaccessible to an exclusive-pivot argument.

## 1. Physical inputs, eligible exterior

Use the original strict-subpole mass, actual spin seam and lattice/calendar hypotheses of R107–108 (particularly the compatible 4 | N and even macrogrid for the rough Peierls bound, no collapsed retained square). Native all-81 path arithmetic gauge kernel at `060bbb817a775fdffec43e2393f6dc53f626bba1`, stage35/gauge **averaged_compact_block.md** blob `6344e448e447f0f84770451e227539759b0bad19` (1)–(3), stage40/compact **averaged_compact_coercivity.md** `1beefc7b0e9bdb2de891f5365aa99fa1f3f5839d` (1)–(3),(6),(9), as audited in R107 **lift_mgf_candidate.md** `e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4` §3. At each fixed fine U it draws *independent* first retained links with unit-Haar densities proportional to exp(h m·v), h=β|M| ≤ β. For X_e=h(1−m·V_e), E exp(t X_e)≤(1−t)^(-3/2); X=0 when h=0. Taking the right derivative at zero yields E X_e ≤ 3/2 at EVERY fixed U. Use the reference law P=H/m₀ on the same gauge history, normalized positive maximal comass H of PR #53 `548321c0d44bf166c895ad11d69bf25978425a54`, **critical_mass_subpole_signed_chessboard.md** `f2f17d338387bba7ef075c905fcffe116fae9151` (1)–(5). The original signed normalized vacuum on gauge events is pH, |p|≤1; m₀∈[1,1+ε_N], ε_N≤C exp(−c_s β²). All descendants, if present, are integrated with their genuine kernels: for a first-gauge-only event they change no marginal. This NEVER conditions on unintegrated Grassmann variables.

Let T be a fixed collection of n first-coarse squares, possibly including a full collar around specified cores. I_s denotes chord >s (boundary choices immaterial for interior radii). Choose 0<ρ≤δ/32, 0<δ≤1/8, βρ²/logβ→∞. R107 **coarse_polymer_sources_candidate.md** `9ca45876b5a601f11f6b171fece474258b48f2c4`, §1, gives H(I_ρ(P))≤H_N exp(−c_*βρ²) for each P. Disintegrate P over Y and define d_y=E_y(1−p). Except on P_Y-mass at most
```
  4 (H_N/m₀) n exp(−c_* βρ²) + ε_N/ξ,
```
every face of T is ρ-green simultaneously with conditional probability ≥3/4, and d_y≤ξ. This is a union bound then Markov, not uniformity in arbitrary pinned exteriors. It works e.g. for n≤polyβ, or n≤exp(c_*βρ²/2). It costs only exp(−O(βρ²)) in general, not superpolynomial in N. There is no per-assignment union cost on this exterior set.

For a disjoint assignment of red S⊆T and green G⊆T, k=|S|, require that the four-edge rims of the k red squares be pairwise edge-disjoint, and each prescribed green square shares at **most three** edges with the union E of the rims. Y may read fine U and first retained links **other than E**, or functions thereof. It need not read all U; do not reveal a later block depending on E. For a family of assignments on a common Y, the same conditions must hold for each set of altered links. No independent draws of distant fine regions are assumed.

## 2. A non-Abelian, product-Haar-preserving planting map

Let s=δ+2ρ, pick a fixed unit quaternion b with class angle θ=(1/2)arcsin(s/2). Its fourth power has chord s from identity. Its own chord is
```
   d=2 sin[(1/4)arcsin(s/2)] ≤ s/[4 sqrt(1−(s/2)²)] ≤ (2/7)δ.
```
Use sin u≤u and arcsin u≤u/sqrt(1−u²). In any chosen orientation/start on a red square write its four *traversed* links as q₁,…,q₄ (invert the stored coordinate on backwards traversal), and set H_j=q₁…q_j. Send
```
   q'_i = H_(i−1)^(-1) b H_(i−1) q_i,       H_0=1.
```
The new partial product is b^i H_i by direct induction: the full holonomy becomes b⁴H₄, not four independent rotations in unrelated frames. Each stored link moves chord exactly d. On each rim this is triangular in original traversed coordinates; recovering q_i sequentially from q'_i uses H_(i−1)^(-1)b^(-1)H_(i−1). Its inverse exists everywhere. Product Haar is preserved by iterated fixed-left Haar translation conditionally on previous traversed variables (integrate the last coordinate first). Inversion relating stored and traversed links also preserves Haar, and disjoint rim coordinates permit all k maps simultaneously. This is a change of variables at fixed U and frozen outside links, not a claimed symmetry of their nonuniform Gibbs density. Fixed b in a computational frame need not be covariantly chosen, since all group data and inequalities are evaluated pointwise, and initial/final events are gauge invariant.

On the reference event every face of T has chord ≤ρ. On each red square the final chord is ≥s−ρ=δ+ρ>δ by reverse triangle and left/right invariance. On each specified green square it is ≤ρ+3d<δ by product-chord telescoping. Thus the image lies in the desired original sector C={S red,G green}, although no red edge need be private from G. For example isolated unit red rims and every other square in a finite box green satisfy this whenever different rims are separated by more than one face diameter, regardless of an immediately surrounding full green shell. The test below also checks a genuine green square containing three changed edges from different rims. A fourth shared edge is not covered.

## 3. Native energy cost and signed sector, not a toy reweighting

Use both triangular transports T_+ and T_− of §2 with b and b⁻¹, respectively. The **original** prefixes H_(i−1) are the same in both maps, so the *traversed* unit quaternion images add to 2cosθ q_i by b+b⁻¹=2cosθ·1. For an originally inverted edge convert back to stored coordinates by ordinary quaternion conjugation, which is real-linear: the two *stored* images satisfy v'_++v'_−=2cosθ v as vectors in ℝ⁴. Each map separately is a product-Haar-preserving bijection. Each red output still has chord ≥s−ρ independently of which sign was chosen, and both preserve every required green status.

At fixed U let k(V|U) denote the genuine product of its first-link Haar densities; all unaltered factors and all actual normalizers cancel in ratios. The algebra just proved gives, for every V, without a good-noise event or cutoff,
```
   sqrt[k(T_+V|U)k(T_−V|U)]/k(V|U)
    = exp[(cosθ−1) β Σ_(e∈E) M_e·v_e]
    ≥ exp[−4kβ(1−cosθ)] = exp[−2kβ d²],
```
since |M_e|≤1 even when its mode is undefined. Let A be the reference event "all T face chords ≤ρ". At fixed U and outside E, each image T_± A lies inside the target C. Their images may strongly overlap; use the arithmetic **mean** of the integrals, not their sum or their union mass. Change variables separately, then apply arithmetic ≥ geometric at each common reference V. Finally disintegrate over the same U and frozen outside variables given eligible Y (or first test against any nonnegative multiplier of Y). This proves the uniform conditional comparison
```
     P_y(C) ≥ exp(−2k β d²) P_y(A).                                   (1)
```
There is no source-dependent action, Jacobian, reference-noise probability, first-order likelihood penalty, or cap-volume cost in this comparison. The antecedent P_y(A) might of course be very small at an arbitrary y; §1 gives ≥3/4 on the stated common typical set. For k=0 the identity extension is immediate. One can also take a nonnegative multiplier of fine U and spectator first coordinates outside E in (1) before disintegration; this does not compare signed source-dependent densities.

With βδ²/logβ→∞ one may choose ρ=(δ/32)(logβ/(βδ²))^(1/4) for large β, so βρ²/logβ→∞ and ρ/δ→0. For a moving δ→0, d/δ→1/4 and the exponent in (1) is (1/8+o(1))kβδ²; this is a constructive lower bound, **not** a matching large-deviation rate. At fixed δ the limiting exponent coefficient is 2[2sin((1/4)arcsin(δ/2))/δ]², not exactly 1/8. Alternatively fixed ρ=δ/32 gives the stated nonasymptotic cost and allows the larger windows of §1.

Choose ξ=sqrt(ε_N), k≤κβ/δ² for a sufficiently small κ depending only on the subpole constants. Formula (1) gives ξ/P_y(C)≤C exp(−c' β²). For every eligible assignment on the same exterior set the true own-sector denominator in P units satisfies
```
 E_y[p 1_C] ≥ P_y(C) − d_y ≥ (1−C exp(−c'β²)) P_y(C) > 0.
```
By R108 **conditional_bridge_candidate.md** `4bc35a3e57e51180a2e2ebca5859decda16a67cb` (1),(3),(5) and its review `83bad31cfffe443076d942837b4b8b4aa49bd88d`, the complete integrated mixed-source density n(t) in H units has n(0)=p, ||n(t)−p|| in the weighted source algebra ≤exp τ−1, with the true R107 price per physical row and all coincident/Grassmann coefficients retained. Dividing E_y[n(t)1_C] only by its **own original signed** E_y[p1_C] gives distance from 1 at most (exp τ−1)/(1−C exp(−c'β²)). The log is thus analytic in the same weighted ball τ≤log(9/8), irrespective of the tiny absolute probability of C. This does not invert a Pfaffian at a singular field. No physical source equality between differently planted sectors, decay with distance, arbitrary neighboring red patterns, or unconditioned remote angular cancellation follows.

## 4. Complementary case where only one link per red is available

For completeness: when each red square has one exclusive unobserved pivot in no other red or specified green face, the other three links need not be editable. Freeze U and all nonpivots. The R107 exact Haar optimal missed-cap probability q*(β,δ) from **coarse_noise_lower_review.md** `299967b51226872f6779ffb7f7f1d92625bb9373` applies independently per fixed pivot. The green event is now measurable on the frozen variables. Averaging gives P_y(C)≥(q*)^k P_y(all G green). For moving δ with βδ²/logβ→∞, take t=β(r²−δ²)/2∈[0,1] in the reviewed radial integral. The numerator is ≥c(δ/β)exp(−βδ²/2) from r sqrt(1−r²/4)≥cδ there, while the denominator is ≤Cβ^(−3/2) by the Gaussian half-line integral. Thus q*≥c sqrtβ δ exp(−βδ²/2). No asymptotic independence after conditioning on Y. On the typical exterior §1 this also gives true own-sector normalization for |S|≤κβ/δ² with the full G not required to have pivots. This is independent of the four-link planting construction.

**Validation.** Exact Fraction/periodic quaternion test `python3 -I -B verify_sector109.py`: 1,536 torus incidences, three-edge and forbidden four-edge green geometry, 159 nonflat rational quaternion output marks, 4,096 distinct outputs of the inverted-link triangular Q8 permutation, 16 two-draw control fibers. The rational Cayley step δ/7 used in the finite fixtures has fourfold chord ≥9δ/8 and link chord ≤2δ/7 (same placement margins, not the optimized-angle coefficient). `Sector109.lean`, actual Lean 4.36 `lake env lean -t0 -DwarningAsError=true`: nine finite Cayley, geometric margin, paired-score/noise, denominator and exponent identities/inequalities, standard axioms only. Neither test substitutes for the Haar/physical-measure derivation. No new G, no score, no D06 completion.
