# E14: the actual remaining mixed diagonal stress fits a Euclidean-frequency / stochastic-energy wedge

Original Wilson–Majorana D06 **Issue #300**, evidence **PR #303**, operator Renko6626; native OpenAI Dot Astra mathematical author, separate native AI reviewer. Input bb0ea8110175cdcb8a7bbdfe9d25ead068a1c24b, frozen acceptance at commit 496b64b7c802cf87e13431a8b22630ea45a352a2. No Codex, no route/credit change. Actual inputs: R141 ward141.md 39ee8a6a75d999ead31524edeff52e23edb398d1 §§2–5; R142 ward_slow142.md 101030f9bf6adcc7dce9a929df64f8cbfd9ba11a §§1–4, ward_locality_split142.md f50d2d14176a51ef8f130b0529c3809096e87ad4; R143 ward_radial143.md 19968dcd04c41c5cb153ebab174f652e394b979c §§1–4, ward_radial_referee143.md 75ba50f0e20a22a651872d483afbcfd98ff1ec3c (budgeted EM taper); R134 clip_entropy134.md 910b34a068585baa255d1135b4571d86ac7204f4. The native complete B and its real spatial profiles, including their bounded transverse half-cell multipliers, are those papers' actual ones. They include the physical electric and magnetic clovers, Haar and Majorana terms. Only on the R142 selected/individually centered mass average may the onsite mass piece and its mixed terms be withdrawn. Retain remaining two-hop, same-type and EM interference, actual plaquette–fermion force and all original contact prescriptions. No new microscopic stress dynamics or physical spectral gap is assumed.

**New result.** The R143 Euclidean upper cutoff did not tie a stochastic eigenvalue to its *own* Euclidean temporal frequency. Without assuming a dispersion relation, the full original bounded-h E14 estimate at the physical poly(β)W²B0 budget is equivalent to an estimate at that budget for the signed statistic below. Every term in it has actual Euclidean frequency θ≠0 and actual constrained stochastic energy
```
  0 ≤ λ_st ≤ C A (log N)^4 (loglog N)^2 |θ|_tor²,       A=β+R²(1+logβ)² .
```
On its main set of lag scales the coefficient is only C A log²N. The other terms involve O(loglog N) terminal dyadic scales and only O((log N)^2 loglog N) nonzero Matsubara labels per scale. In all cases the spatial soft roster is unchanged. This is a physically paid replacement of the *test*, not a statement that all unprojected source spectral mass outside this region vanishes. The surviving slow nonstatic correlation has not been bounded.

## 1. Change the positive thermal stencil before changing any measure

Write q=exp(−h) for a forward strict pair of original neutral positive transfer eigenvalues with row weight p_i and p_j=q^N p_i. Periodic gauge fields, actual AP trace, same strict subpole; K=1, β=4 log N, W≈N^-1 or N^-1/2, B0=W³+W N^-γ with 0<γ=.001695952...<1/128. Keep L the first R142 dyadic ≥sqrt(B0/W³), w_l=min(1/l,W² l). Work on l≥L; the removed short lags cost O(polyβ W²B0) by the genuine R142 bounded-h full oscillator, extended above its fixed H0 by the positive separated B(4) moment. No high-energy intrinsic norm by itself was asserted.

Let k=ceil(log₂ N), a_N=log(4k), and J be the first old dyadic ≥N/[64(k+1)a_N]. Cofinally L≪J≤N/4, including fixed P because N^(γ/2) beats every fixed logarithm. Use BOTH families below, with intentional overlap and the same w_l:

* Main: L≤l≤N/(2k+2), order 2k;
* Terminal: J≤l≤N/4, ordinary order 2.

An order-2j reading is the real finite difference at l,2l,...,(2j+1)l with coefficients (−1)^a binom(2j,a) at (a+1)l. Before any approximation its true folded native kernel for the complete Hermitian source is
```
  K_l^{[j]}(h) = (1−q^l)^(2j) [q^l+q^(N−(2j+1)l)] .
```
Reverse arc has the same sign precisely because the difference is EVEN. Both arc lengths are ≥l under the family guard. Ties vanish exactly. Let g denote the old long ∑w_l K_l^{[1]}, g' the two-family sum. Uniformly in EVERY h>0,
```
  g' ≤ 3g,              g ≤ C k² log(4k) g' .                (1)
```
For the upper bound (1−q^l)^(2k)≤(1−q^l)², reverse arc ≤q^l; count at most two families. For the lower bound recall the elementary R141 g≤C m(h), m(h)=min(h,W²/h), by summing x=lh below and above 1; also g≤CNh² by w_l≤1/l. For h<1/N the last ordinary terminal lag l∈(N/8,N/4] has w_l≳1/N and K_l^{[1]}≳(Nh)². For 1/N≤h≤1/J a terminal bin with lh between 1/8 and 2 costs w_l≈m(h) and K_l^{[1]}≳1. For h≥1/J with a_N/h≥L use the first dyadic l≥a_N/h. It is in the main family since l≤2J a_N≤N/(2k+2), and (4k)^−2≤q^l≤(4k)^−1. Bernoulli gives (1−q^l)^(2k)≥1/2. Now w_l≥m(h)/(2a_N). If a_N/h<L, already q^L≤1/(4k), the L-term is ≥w_L q^L/2, and all old long terms together ≤2 w_L Σ_{a≥0}2^a(q^L)^(2^a)≤C w_L q^L. This last case includes arbitrarily large h: (1) compares the *long kernels* directly without confusing the unbounded-energy stress norm with the controlled oscillator. The old short/hard bills remain the R141/R142 bills, not unproved high-h input.

As in R143 smear both complete native endpoints independently by the m-fold convolution of a uniform box on {0,...,b−1}, m=ceil(C_p log N), b=floor(l/(16m)), cofinally b≥2, with support d=m(b−1)≤l/16. Both native arcs gain D=E(q^u)E(q^−u) in [1,q^−d]. The smeared K_l^{[j]} is ≤8 times the UNSMEARED ordinary predecessor K_{l/2}^{[1]} since both exponents after loss d are ≥l/2 and (1−q^l)²≤4(1−q^(l/2))². w_l≤2w_{l/2}; two families cost only a further factor 2. Only extra predecessor L/2 is already paid. Thus (1) still gives lower comparison to the smeared test and its upper bound by a constant times the original plus its short budget. Poly(k) comparison costs only polyβ, as allowed by the actual target. If using selected/centered-average subtraction, the smeared two families define a common positive native squared seminorm; predecessor bounds for each of B and M give O(polyβ W³), O(polyβ W⁵) respectively, hence by Cauchy the *entire* onsite and mixed difference costs O(polyβ W⁴). No binomial total-variation factor occurs in this native step.

## 2. Price signs and support in the genuine Wilson reader

All shifted lag pairs have circular time distance ≥15l/16, also on the reverse arc. Apply the true R141–R143 unfiltered separated two-mark signed-to-positive/Wick comparison, exact full radial Ward reassignment, decoded/tapered EM representative, in that order to each reading. Same-clover mixed and two-hop terms are not separately bounded. The absolute per-spacetime-pair comparison for a transformed full mark is O(polyβ exp(−3β/2))+sp (worst: the R143 taper, not a new small covariance). The absolute temporal coefficient sum per lag after probability smearing is at most 4^k≤4N². The true soft spatial normalized counting mass is O(W³) by R142 §1, each real spatial profile has squared 1-norm ≤CN³, and ∑w_l≤CW per family. Therefore the cumulative absolute price is
```
   O(polyβ · 4^k W⁴ N³ exp(−3β/2))+sp ≤ O(polyβ W⁴/N)+sp
            = o(W²B0).
```
Using only counting mass O(1) in this particular calculation would not suffice at k=ceil(log₂N) on both calendars. Per-mass means cancel in the finite difference. This estimate does not apply IBP to a spectral projection.

Now run the actual R142 split-range one-form heat comparison separately at each l: t_l=c_p l²/(A logN), Λ_l=B_p logN/t_l, with R=Cβ²log(2+β), A=β+R²(1+logβ)². Supports of the actual R143 mark gradients are O(R), separated by ≥cl. Choose the tilt M_p logN/l and then c_p small, B_p large. This gives any fixed power N^-p per heat reading, absorbing the polynomial number/cost of all alternated signed terms. Since t_l≤N², the original-to-constrained full heat comparison through the killed/reflecting cones with original exit probability b(t_l)≤polyβ N^-18+sp is still paid even at 4^k WN³. Follow it by the exponentially small upper-tail removal in each law. Thus use, *on both ends of each lag*, the same bounded-operator stochastic filter
```
    Z_{x,l}= exp(−t_l H_R/2) 1_[0,Λ_l](H_R) (Y_x−E_γ Y_x)
```
on the true stationary constrained adjoint γ, where Y is the single complete R143 modified stress as specified above. All componentwise stochastic zero modes remain admissible. No Hodge equation on a reflecting boundary; no pointwise bound on filtered Z is needed.

## 3. Joint Euclidean-time frequency and stochastic-energy restriction

Physical-lattice time translations and H_R strongly commute by symmetry of the true stationary form; θ is represented in (−π,π], θ=2πn/N. The real temporal multiplier at lag l on the positive Euclidean translation spectral measure of that common Z and each real normalized spatial Fourier profile is
```
 Re{exp(i lθ) (1−exp(i lθ))^(2j)} · |b^-1 Σ_{u=0}^{b−1} exp(i uθ)|^(2m).
```
This multiplier is SIGNED; positivity was used earlier only for native thermal pairs, not for the projected stencil. At fixed time the **spatially summed total mass** of these positive measures is ≤C polyβ uniformly in l: by unitary discrete spatial Fourier Parseval in the Hilbert space L²(γ), sum over the full orthonormal real modes and divide by N³, giving N^-3 Σ_y ||Z_{y,l}||²≤polyβ. The actual transverse half-cell filters act by bounded spatial multipliers (or the paired sine/cosine rotation with bounded norm); the soft roster is a subset, with bounded convention multiplicities. Uses contraction and raw all-field polyβ norm; no unproved individual Fourier covariance bound.

For all main l drop every |1−exp(i lθ)|≤1/4; this includes |θ|≤1/(4l) as well as analogous alias neighborhoods. Absolute cost summed in l is at most C polyβ W·4^(-2k)≤C polyβ W N^-4=o(W²B0). For both families drop |sin(θ/2)|≥2/b: geometric-series bound 4^(-m) times at most 4^k, harmless to any requested polynomial precision by enlarging C_p. The terminal θ=0 vanishes exactly already. Thus the main family has
```
  1/(4l) < |θ| ≤ C_p log N/l,     |1−exp(i lθ)|>1/4,
  0≤λ_st≤Λ_l ≤ C_p A log²N · θ² .
```
Terminal l≥J implies N/l≤64(k+1)log(4k), and θ≠0 implies |θ|≥2π/N. Hence Λ_l≤C_p A log²N[(k+1)log(4k)]² θ² even there, and |n|≤C_p (k+1)log(4k)logN after the same upper cutoff (use shortest cyclic labels). Only O(loglog N) dyadic terminal l exist. This proves the stated single wedge on the common translation/stochastic spectrum at the original physical budget. Relative to (1), ignored terms costing O(polyβ W²B0) remain so on multiplication by k² log(4k). The original physical h is not identified with θ or λ_st, and the scale-dependent filters are not all one operator. No cancellation/smallness for the remaining signed parabolic-sector source has been inferred. The full signed, tuned, interacting continuum rotation and D10 questions remain open.

**Native replay.** Lean 4.36.0, actual audit project: `lake env lean -t0 -DwarningAsError=true /absolute/path/WardBandpass144.lean` exits 0 with six finite real-algebra declarations, propext/Classical.choice/Quot.sound only. Initial syntax/linter errors (identifier and redundant positivity assumption) repaired. `python3 -I -B verify_ward_bandpass144.py` exits 0: six immutable source hashes, 320 exact rational cyclic two-arc and smearing kernels, 210 Bernoulli-height checks, 36 full cyclic translation polynomials and 6 finite calendar power checks. These check the displayed finite algebra, not the interacting measure/SDE/continuum analytically. Separate AI scope review, not human refereeing.
