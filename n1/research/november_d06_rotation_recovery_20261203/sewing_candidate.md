# Sharp area law for loss of boundary-class memory in an isolated Wilson cylinder

D06, original Wilson–Majorana, Issue #300 / PR #303. Human operator Renko6626; native Dot Astra research, no Codex. Input `5d84cfa2cb9689701c67dc49c430bc12807b1154`, [R108 elementary seam](neutral_candidate.md) blob `85cd652a821b7b9e59b750325b4b28a822920963` §§1–3, [independent review](neutral_review.md) `f2b1f0338960c369045686b58175ab0543a4b0a9`. All face weights below are the original SU(2) Wilson gauge weights with Haar measure. This is a **diagnostic with all off-cylinder couplings removed**, not the four-dimensional physical conditional law. Here “area” is the integer number of crossing plaquettes, not a claim about confinement.

## The measure that is actually integrated

Take n≥3 separate tangent links on a cycle per level, w≥1 successive levels of crossing faces, no collapsed bonds; equivalently w layers between w+1 tangent cycles. Hold the two end cycles fixed. Integrate each of nw vertical join links and each of n(w−1) interior tangent links exactly once against unit Haar. Include just the nw crossing faces, no cap faces, transverse plaquettes, fermionic terms or auxiliary block factors. Write M=nw and k(g)=exp[−β(1−Re g)]/Z₁, Z₁ its Haar integral. Unscaled Wilson weights give an extra common Z₁^M which cancels in the comparison below.

For one layer the crossing words are Uᵢ hᵢ₊₁ Vᵢ⁻¹ hᵢ⁻¹ cyclically. Independent vertex gauge choices on the two cycles concentrate the end holonomies A,B on one tangent edge each without changing the Haar integrals. Integrating n−1 joins is Haar convolution at fixed last join h, leaving ∫dh k^{*n}(A h B⁻¹ h⁻¹). For χ_d(θ)=sin(dθ)/sin θ the real SU(2) character of dimension d, set λ_d=∫k χ_d/d. Central convolution multiplies scalars λ_d and Haar conjugation replaces χ_d(AhB⁻¹h⁻¹) by χ_d(A)χ_d(B)/d (matrix coefficient orthogonality). Since the product of n independent Haar links is Haar for each interior ring after passing to its holonomy, orthogonality ∫χ_dχ_e=δ_de gives the **exact** class kernel

    K(A,B)=Σ_{d≥1} λ_d^M χ_d(A)χ_d(B),    λ₁=1.                         (1)

No independence of adjacent crossing plaquettes is asserted. Plancherel Σd²|λ_d|²=∫k² and |χ_d|≤d, |λ_d|≤1 imply absolute/uniform convergence for M≥2 including intermediate row operations.

## A representation-uniform hierarchy, with its exact first rate

Let I_d=π⁻¹∫₀^π e^{β cos θ}cos(dθ)dθ. Radial Haar has density (2/π)sin²θ. Integration by parts (sin(dθ)=0 at endpoints) gives λ_d=I_d/I₁. We need more than a fixed-representation heat kernel limit. For integer d≥1 write

    I_d=(β/2)^d [√π Γ(d+1/2)]⁻¹ ∫₋₁¹ e^{βt}(1−t²)^{d−1/2}dt.

Indeed the cosine Fourier coefficient is Σ_{h≥0}(β/2)^{d+2h}/[h!(d+h)!] by expanding exp[(β/2)(z+z⁻¹)]. Even moments of the integral, evaluated by the beta integral or integration by parts, give the same absolutely convergent series. Normalize the displayed t-density to ν_d. Integration by parts with vanishing endpoint factor (1−t²)^{d+1/2} gives

    I_{d+1}/I_d = β E_d(1−t²)/(2d+1) = E_d t.

After folding s=|t| the last expectation is E[s tanh(βs)], an increasing function of s. Passing from d to d+1 tilts its positive density by the decreasing function 1−s². The mean cannot increase: covariance sign follows by subtracting two independent copies and integrating the product of their ordered differences. All I_d>0 by their series; thus

    0<λ_d≤λ₂^{d−1},       λ₂=∫ k(g)cosθ(g)dg∈(0,1).                    (2)

In fact β(1−λ₂)→3/2. Scale θ=x/√β in numerator/denominator of E_k[β(1−cosθ)]. The radial limiting density is proportional to x²e^{−x²/2}, with insertion x²/2 of mean 3/2. The integrands after rescaling are dominated by C(x²+x⁴)e^{−2x²/π²}, since 2θ²/π²≤1−cosθ≤θ²/2 and sinθ≤θ. This step uses no growing-d interchange; (2) already covers every d. In particular c/β≤−log λ₂≤C/β, and its coefficient tends to 3/2 after multiplying by β. We retain λ₂^M itself even at very large M rather than exponentiating a nonuniform Taylor remainder.

## Quantitative normalized sewing, sharp even for thermal mismatches

Define ρ=λ₂^M and Γ=K(A,B)/√[K(A,A)K(B,B)]. Positivity of the Haar integral and nonnegative Fourier weights give 0<Γ≤1. For ρ≤1/2,

    sup_{A,B}|K(A,B)−1| ≤ Σ_{d≥2}d²ρ^{d−1} ≤ Cρ.                      (3)

This is an actual bound independent of endpoint data as soon as M≥C₀β, with an absolute C₀ sufficiently large. Conversely, the diagonal discrepancy is not exactly zero even when only typical thermal classes are tested. Consider x=√βθ_A∈[1/2,1] and y=√βθ_B∈[2,5/2], the R108 mismatch pair. At large β,

    cβ⁻² ρ ≤ 1−Γ ≤ Cβ⁻² ρ       if ρ≤1/2.                            (4)

To prove it, let v(θ)=(λ_d^{M/2}χ_d(θ))_{d≥1}, with leading entry 1. The Gram determinant contains as its {1,2} minor ρ(χ₂(A)−χ₂(B))², and all other two-dimensional minors contribute nonnegatively by the Lagrange identity. Here χ₂=2cosθ, so its difference has magnitude ≥c/β uniformly on the two intervals (integrate sinθ between the angles). The denominators K(A,A),K(B,B) are ≤C by (3), hence 1−Γ=(1−Γ²)/(1+Γ)≥cβ⁻²ρ. For the opposite direction the weights of χ_d are the d phases e^{i(d−1−2j)θ}. Pair conjugates; using |cos(kθ)−cos(kφ)|≤k²|θ²−φ²|/2 gives |χ_d(θ)−χ_d(φ)|≤Cd³|θ²−φ²|. Normalizing vectors of norms ≥1 gives distance at most twice their unnormalized distance. Since 1−Γ is half the squared normalized distance, the upper bound is C β⁻² Σ_{d≥2} d⁶ρ^{d−1}≤C'β⁻²ρ. At arbitrary classes (3) instead gives uniform 1−Γ≤Cρ; the β⁻² factor in (4) is special to small angles.

There is also a converse at *all* widths M≥2: by the same radial estimates Z₁≥cβ^{-3/2} and ∫k²≤||k||∞≤Cβ^{3/2}. Plancherel bounds both diagonal entries by Cβ^{3/2}. The positive {1,2} minor alone thus gives 1−Γ≥cβ⁻⁵ρ on the thermal pair, even for ρ>1/2. Therefore in a logarithmic calendar β=4 log N/K_cal with fixed K_cal>0,

    M/β²→∞  iff  sup_{A,B}(1−Γ) = O(N^{-p}) for every fixed p>0.       (5)

The same equivalence holds for the supremum restricted to the displayed thermal intervals (in fact even a single sequence in them). Sufficiency is (2)–(3); necessity on any subsequence with M≤Lβ² uses the uniform lower cβ⁻⁵exp(−CLβ) and chooses p sufficiently large. For a fixed physical power only, a sufficiently large constant times β² suffices. For n=4, w=ceil β³ yields exp(−Ω(β²)) cost, while w=O(β²) does **not** give all-power precision. R108's n=4,w=1 order-one thermal obstruction is compatible with this thick-buffer result. At no point are normalized thin Γ factors multiplied to obtain (4).

## Endpoint responses with arbitrary separate positive caps

If independent positive finite cap measures on two disjoint end regions contain arbitrary local interactions or end plaquette weights, integrate them against (1), reading their boundary holonomies A,B. There must be no cross-cap interaction except this very same *empty isolated* middle strip. For normalized reference cap laws P_L,P_R the joined law is K(A,B)(P_L⊗P_R)/E[K]. If η=sup|K−1|≤1/2, its total-variation **norm** distance to P_L⊗P_R is ≤2η/(1−η), uniform in the two positive cap laws, even if either is conditioned on an arbitrarily rare positive-mass end event before sewing. For bounded cap functions f,g this bounds the joined |Cov(f,g)| by 6η||f||∞||g||∞/(1−η), by subtracting product expectations and using the corresponding marginal bounds. These are normalized connected *cap* responses, not only vacuum weights. Unbounded marks require end moment budgets; signed zero-mass caps are not covered. The geometric dependence of exterior cubes and the physical Majorana insertions cannot be put into two independent caps by fiat.

## Physical scope and checks

The entire crossover (4), necessary thickness (5) and the positive end-response bound refer only to the isolated gauge comparator. The **original** four-dimensional collar shares its joins and tangent links across transverse plaquettes and is coupled through the Pfaffian, source jets and retained kernel. Its interior rings no longer integrate independently against Haar. Local GOOD guards do not restore (1). Neither the original physical scalar's h,p∼a band nor its signed far angular covariance is estimated here; D06, score and obstruction register unchanged.

Finite checks: `python3 -I -B verify_sewing109.py` directly sums 152 quaternion-group ring integrals, including four literal double-layer sums with 512 middle-ring link assignments each (nonuniform nonabelian central weights), compares 320 exact radial/Laurent coefficients and 216 exact Gram expansions. `Sewing109.lean`: four finite tilt/Gram/normalized-gap/connected-cap identities or inequalities compiled under Lean 4.36, trust 0, warnings as errors, standard axioms only. Neither is a mechanization of Haar spectral analysis or the interacting theory.
