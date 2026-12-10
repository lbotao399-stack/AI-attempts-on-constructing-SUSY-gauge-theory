# R123: unrestricted-order angular fusion on the original mixed Wilson source

D06 / Issue #300, PR #303; human operator Renko6626; native Dot Astra AI analysis, no Codex. Input PR 46b9bc4d2e951d018f9dce1f5a054ecf4b349d18, live main 30547abd7e244914dc7db866fa854e93794b83bb; original frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Same original Wilson–Majorana, all AP, strict inner subpole, β=4 log N, cofinal admissible even calendars, and centered-per-mass prescription as R122. No new regulator, score or accepted trajectory.

**Result.** For S=.27ℓ+3.9M≤.60β write A,B for the two raw leg degrees, or their genuine R121 coefficient isotypes on the prescribed hot edges and raw bounds on the rest; D=A+B. With the cheaper whole orientation, all compatible complete mixed V rows with min Σ i_e D_e ≤ 10⁻⁶ β(1+ℓ) have the physical hard estimate poly(β)W³ at hard temporal frequency and c/N≤W≤1. On the full mixed V, a separate raw peel and δ=5·10⁻⁶ give
$$
 H_V(u,W) \le \mathrm{poly}(\beta)[W^3+N^{-\gamma}],\qquad
 γ=64\log(347/50)δ+6δ^2 .
$$
Thus γ≈0.000620 rather than 0.000000930; it is **not** 3. The second δ is not the global unconditional site cap. The cofinal onset is unquantified. This development controls even arbitrarily high mark orders on a single genuine face on these rows, not by declaring every local count small and not by imposing a new charge projection.

### The same gate on the two placements

The actual F, J, T, X, two-clock adjoint, angular parameter and lower-cutoff limits are as in jsharp122 (962be0f7cb2ce90a5e599b1fa0300e14dcc9ffd0), polar122 (0bd69f540d55eb608aeaf3bc8b4e3733a8fcb72a) and their independent reviews. Choose the conjugated leg A; for B cheaper reverse the *entire* chronology by adjunction. Use exactly tilt122 (2f05a81153729052f078636cbe3f24ff5922a8e5) and tilt_review122's real individual-chord gate Φ=1−(1−ψ(x))∏_p(1−φ(x_p)), with φ .428 to .43 and ψ 500 to 501 on total x. Each nonzero complementary integrand has every x_p≤.43 and total x≤501. For each positive lower cutoff and each finite ordered roster, this gate does not depend on signs in the box derivatives, on the uniform box parameters, or on the gauge field. The first derivatives sit on the exact coefficient, ∏(2A_e)^{h_e} by real Bernstein; the second mixed derivatives use genuine independent uniform box interpolants. Only *after* differentiating do we upper bound the gate for a norm. At both orientations, the resultant chord u_e=|Q_e−1| is at most its cumulative individual chord. On this complement s_p=Σ_{e∈p}u_e≤d=.43, every resultant angle is ≤1.01 u_e, and the total resultant angle is bounded by 1.01·501. No assumption of independent physical gauge fields. The far Φ midpoint and actual adjoint cost poly(β)exp(−.37664β) on Q_p=Σ_{e∈p}A_e D_e≤β(1+ℓ)/2800. We will always impose this; it follows from the total Q≤5·10⁻⁶ β(1+ℓ) used below. In particular no midpoint estimate is subtracted to bound a dressed site operator.

### Uniform-in-order auxiliary estimate; why the earlier 9β/40 ceiling is unnecessary here

Let I_β=∫θ²dν_β=(3+o(1))/β under the true Wilson electric logarithm. In the positive majorant of a fixed paired ordered integral, we may replace a truncated θ²ν_β by the full measure on each variable (drop the truncation on the final nonnegative envelope). Normalize by I_β. R121 uniform121 (73493c63424eb2c05b8146061e1a181f1db03e35) establishes for the actual uniform t∈[−1,1] and G=exp(tθ L) that αI=EG has 1−α=O(β⁻²), and for every unit direction v in the real quaternion coordinates, q=.99,
$$
 \log E e^{qβ\langle v,G-α\rangle}\le .187.
$$
This uses the angular directions of the true measure and the independent second box interpolant, not a radial exp moment. For contractions by any factor in [0,1] the same log bound holds by convexity. Ordered left or right multiplication by previous real unit quaternions is orthogonal. The R120 exact martingale recursion with coefficient α^{h−i} and final drift 1−α^h≤h(1−α) holds for *every* integer h, with no restriction h=O(β). Hence by the same per-face net on at most four actual edges and independence of the auxiliary edge variables,
$$
 \mathbb P(s_p>r)\le K^4\exp[-a qβr+(.187+C/β)n_p],\quad a=.995,
 \qquad n_p=\sum_{e\in p}h_e .
$$
The frequency q is fixed and the drift remains C n_p/β, not O(1) at arbitrarily large order. We KEEP the exponential in n_p rather than claiming a free angular bound.

Set g=(1/2)(11/10)(1.01)². The strict linear budget aq−4gd>1/50 is crucial. For a face with marks, integrate the positive tail using s_p∧d and the last display:
$$
 E e^{4gβ(s_p\wedge d)^2}
 \le 1+ 8gβ K^4 e^{(.187+C/β)n_p}\int_0^d r e^{-βr/50}dr
 \le (1+C'/β)e^{(.187+C/β)n_p}.
$$
No growing K per visit; K⁴ is paid by the real integral O(1/β). A mark-free face costs exactly one. On the true complementary gate majorize the real magnetic product by ∏_p exp(gβ(s_p∧d)²), then drop the gate only from this *positive angular expectation*. Apply four-overlap Hölder/Finner by successive independent auxiliary edge integrations as in dense121. Four spatial faces contain each stored edge, hence Σ n_p=4n, n=Σh_e. There are at most 4m faces with marks, m≤ℓ+O(1)≤O(β). The result is at most exp[(.187+C/β)n+C'm/β]. This bound is valid simultaneously on all face-orders, all rosters, both adjoints, ordered noncommuting products and their inverses. The price per mark, including the true I_β, is therefore <3.65/β, using eventually I_β<3.01/β and .187+C/β<.188. This is the trade: an exponential in n with a *known small* base in place of R121's count cap or R122's crude weighted 39/β.

### Derivative sum and its source meaning

Use polar122's real-base angular increase ≤1.04 r_e and |y_e|≤r_e on r_e<.03. Apply (x+y)²≤1.1 x²+11 y² facewise to the actual R119 scalar relative thermal estimate. The real price is gβΣ s_p² just integrated. Four-face incidence Σ_p(Σ_{e∈p}r_e)²≤16Σr_e² gives a remaining complex scalar price no larger than
$$
 [\tfrac12\cdot 11\cdot16(1.04)^2+64]β\sum r_e^2<160β\sum r_e^2.
$$
Here 64 includes both imaginary magnetic half-ratios and both electric kernels as in polar122, not a price charged once per jump. Total real angles are bounded on the original gate, including all intermediate displacements in the local Fock/relative rows; their path length is ≤(π/2)501 even before cancellation. In the negative-mass absolute comparison the real mark has sup exp[O(β(501+Σr_e))]=exp(o(β²)) with the radii below. The trace-nuclear, designated hop and fixed-rank Fock factors have only exp[C(501+Σr_e)] costs on the same tube; this C is never raised to n. The mandatory derivatives and all remaining complex path coefficient growth are exactly those in jsharp122: 2A per mark and exp(8Σ D_e r_e), respectively.

Give each active edge with h_e>0 a total radius R_e=20 A_e/β+β^(-2/3), divided by h_e on its circles; for the common upper bound extend the sums to all A_e>0. In addition to Q_p, impose max R_e<.03. For any deterministic h, Cauchy gives ∏(h_e/R_e)^{h_e}; ordered label count divided by n! is 1/∏h_e!, and h!≥(h/e)^h. Thus after summing,
$$
 C\,\mathrm{poly}(1+ℓ)
 \exp[160β\sum R_e²+8\sum D_eR_e+C\sum R_e]
 \prod_{A_e>0}(1-z_e)^{-1},
 \quad z_e={2\cdot3.65\,\mathrm e\, A_e\over βR_e}.
$$
Here z_e<.994 and z_e≤20 A_e β^(-1/3); log of the product is o(1)(1+ℓ). As in jsharp122, ΣR_e=o(1)(1+ℓ) and O(β^(1/3)+1) uniformly. The only leading log cost is [64000 ΣA² +160 Q]/β. It is ≤.3208(1+ℓ) for Q≤5·10⁻⁶β(1+ℓ); strict path margin .7 exp(1/3)<1 pays all projected multiplicities and o(1) length costs. The midpoint raw shell continues to have its own R118 budget, not this price multiplied by its previous price.

For distant anchors first take the exact R119/jsharp122 real Haar rearrangement at fixed real parameters. On disjoint balls the scalar ratios are separate, and the difference of the even Fock coefficients has the same exp(−cg_dist) after the designated-hop local approximation on these tubes. Extension on independent circles at the two anchors, reflecting the bra, uses only each anchor's own radii and auxiliary variables. The total real individual chords on each actual gate are ≤501, so the Fock/relative locality price remains exp[C(501+ΣR_e)] at each anchor. Two independent applications of the positive angular estimate and the series sum retain this distance decay. Near anchors cost polynomial overlap and the two single-anchor Hilbert norms. Untouched k factors cancel for the ordinary midpoint, and both original midpoint orientations are restored from the same complementary Φ far errors. Take order→∞ at fixed lower cutoff and then remove that cutoff on finite PW rectangles and genuine X thermal columns as in jsharp122 §4 and tilt_review122 (order disks for the finite-parameter multivariate marked midpoint, no presumed bounded inverse on a full infinite hopping expansion). Positivity was used only for the angular *majorant*. Apply the R118 matched two-placement commutator **difference** and its reflected Hermitian parts. Reconstruct the genuine odd CAR endpoints of the original two clocks in their own chronological positions, including AP crossing sign, disjoint adjacent/equal products and true overlapping undivided fixed-rank comass; a gated jet alone is not a literal source. The compatible projections and transverse Gram are on the original complete contracted groups as in R121 middle121 §3. This gives poly(β)W³ for the stated spend with max R_e<.03, no time-volume loss. In particular if Q≤10⁻⁶β(1+ℓ), max A²≤Q and (1+ℓ)/β≤2.23 imply 20 max A/β<.03 with strict uniform margin, proving the first claim.

### Full V: remove an expensive radius without paying it

Before coefficient projections remove the raw shapes with any total original link degree D_raw>β/700 on S≤.60β. Such tuples have ℓ>β/700−O(1), and their total absolute raw coefficient with every fixed length polynomial is ≤poly(β)(.7)^(β/700) by the original bounded number of anchored nonbacktracking walks (5s≤.7). This is an actual literal raw subsource with the R118 signed tail reconstruction, not a statement that its site cost is small. Its amplitude exponent exceeds .3/700 > 8 log(347/50)δ + 3δ²/4 for δ=5·10⁻⁶. On the retained raw rows, any projected or raw A is ≤β/700, so max R_e<.03 cofinally, independent of the total Q. Apply the hard theorem to the raw/true-isotype min-Q≤δβ(1+ℓ) rows. On the bad ones use exactly cofacial122 (17e34aa8ef498256676aca8958c1bd5f21cf2f64) and temporal122 (10432944961d05af15cff8e53dbaf5e445a4510c): failure of *both* exact projected spends implies both stripped raw spends >(δβ−C)ℓ; the four-edge positive-time count gives 8 log(347/50)δ in coefficient amplitude, the true cofacial conditional Berezin/PW estimate gives 3δ²/4 in addition after projection entropy. Restricting the parent raw tuple set only decreases these positive majorants. Both are on the SAME residual, unlike the separate tiny temporal-jet gain, which is not added. Include the original long shape amplitude exp(−.60β), the near far error exp(−.37664β), the exact cofacial innovation overlaps, screened and coherent contacts and the approved original compatible sum. The relative raw/conditional norms are squared in R118's hard-frequency comparison; β=4log N supplies the stated γ without an extra N. Physical minimal W~N⁻¹ needs γ≥3; soft mass curvature, noncontact Ward and the common D10 hierarchy are also open.

**Checks and limits.** Native strict Lean 4.36, lake env lean -t0 -DwarningAsError=true Gate123.lean (10 finite guards, standard axioms only); python3 -I -B verify_gate123.py (five immutable inputs, exact 121-term uniform projection bound, 52 four-overlap Hölder fixtures, 1001 tail and 500 multiplicity guards). These checks certify finite ingredients and not the full Wilson transfer or limiting hierarchy. Independent AI review requested.
