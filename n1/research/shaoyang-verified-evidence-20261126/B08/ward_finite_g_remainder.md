# N=42 weak-coupling remainder: logarithmic quantitative intake

**Scope.** This supplements the N=42 full-chi finite-volume leading coefficient and its exact ±sign margins. The action, all spins/colors, original thermal Pfaffian orientation, and six original compact Ward contractions are unchanged. Primary proof inputs: [PR81 at 43e9be57, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md#L42-L52), its [rooted action/cone proof §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_thermal_mass_root/README.md#L20-L60), [local plaquette proof §§1 and 5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_thermal_mass_root/local_plaquette.md#L7-L30), and [rooted Jacobian source](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e369aa13006958f7e156467b556666ae04b7051a/n1/weak_coupling_measure.md). All conclusions below are fixed period. No numerical positive g threshold, same-regulator terminal coupling, or B08 acceptance is claimed.

## Exact division budget for the actual producer

Write V=N⁴, d=9(V−1), L=log(1/g). Let P_m(U) be the oriented vacuum Pfaffian and A_j(U,m) each original signed two-gluino insertion after taking its physical contractions (replace local inverse expressions by complete Pfaffian minors on singular links). Let C_j^0 be the already calculated scaled leading channel, using a_j=4 for c and a_j=5 for the actual central-difference current or mixing sink. Define

$$
 z_g=\frac{\int P_m e^{-S_W/g^2}}{g^{d+6}L},\qquad
 a_{j,g}=\frac{N^{a_j}\int A_j e^{-S_W/g^2}}{g^{d+8}L}.
$$

For the same normalizers, PR81 gives z_0=K_N P_m(1)>0 and a_{j,0}=z_0 C_j^0, where K_N is the positive total pure-gauge coefficient from the sixteen central orbits. The actual six scaled channels are a_{j,g}/z_g. For all masses in the admitted cap, let

$$
 |z_g-z_0|/z_0\le u,\qquad |a_{j,g}-a_{j,0}|/z_0\le v.
$$

If u<1 then z_g>0. Given |C_j^0|<203 from the interval replay, the channel error is at most (v+203u)/(1−u). The **explicit sufficient** allocation for epsilon=1/20 is

$$
 u\le1/8122,\quad v\le1/40,
 \qquad v+(203+1/20)u\le1/20.
$$

This is one common denominator bound plus six numerator bounds, not an unnormalized accuracy request divorced from vacuum. A working but brutally small uniform analytic floor is available: at N=42 the antiperiodic temporal frequency alone gives a free central singular value at least sin(π/42)>1/21, since N is even and every temporal index is odd. By continuity in real m and orientation from positive large m, P_m(1)>0 and P_m(1)≥21^(−6V). The residue constant K_N is explicit in the rooted proof. This floor cannot by itself bound remainders and is practically inferior to a relative computation based on determinant ratios.

## Annulus estimate without taking a pointwise log-variable limit

The following is a conditional quantitative estimate in the **actual PR81 longest-row charts**, spelling out the exact suprema to be paid. The power 1/L is not obtained by replacing the proof's qualitative g-threshold by a number. Instead use the action and amplitude pointwise error with the original integration measure in r.

Choose r_0<1 and an independent nonconstant-coordinate radius. On √g≤r≤r_0 use the same variables of PR81:
- longest constant link row length r,
- bounded three longitudinal ratios u in [-1,1]³,
- six perpendicular coordinates z=(g/r)v,
- mean-zero transverse coordinates Y=g y.
Put q=g/r²≤1 and W=1+|v|+|y|. The Jacobian contains g^(d+6) dr/r; angular factors, orientations and the remaining smooth chart density are not discarded. The limiting cone energy is the sum of the quadratic forms on v and y in the rooted proof. Finite-dimensional polynomial Gaussian moments in those real variables are integrable.

It is sufficient to validate these **uniform actual chart estimates** on the truncated chart:

1. Both rescaled physical energy Φ_g=S_W/g² and the limiting cone energy Φ_0 are at least κ (|v|²+|y|²). For the y block, the free Hessian gap in the source convention is 4 sin²(π/N)>4/N²×4 =16/N² (at N=42 this is >4/441). To use it for the real chart, independently certify a radius where its Hessian changes in operator norm by less than half the gap. The compact constant-row action is comparable to r²|z|² using the exact SU(2) plaquette deficits and the three pairs involving the longest row; its explicit coefficient and this y-radius set κ. Do not use a Gaussian cutoff as a substitute for proving that inequality.
2. For a concrete bound C_E, |Φ_g−Φ_0|≤C_E(r+q)W^4. The constant-row identity splits the normalized commutators into the longitudinal-perpendicular term, the perpendicular-perpendicular correction q times two v factors, and the compact sine factors with O(r²) relative change. Squaring gives a quartic polynomial with coefficient proportional to r+q because q≤1. In Y the first derivative of the action vanishes at constant links by translation invariance. Taylor's integral formula then bounds the y-Hessian change by the third derivative bound times |A|+g|y|; g≤r on this annulus. This also has the required polynomial form.
3. Let f_g denote the smooth density times the vacuum Pfaffian, or density times N^(a_j)A_j/g² for one of the six source channels. For concrete M_f,C_f and integer p, require |f_0|≤M_f W^p and |f_g−f_0|≤C_f(r+q)W^p. At the center these follow in structure from the inherited complete minor row bounds and PR81's actual clover expansion: h/g has linear cone/curl term and corrections bounded by r|v|, q|v|², r|y| and g|y|². Use smooth polynomial minors and their derivative bounds, not uniform inverse norms on arbitrary links. The continuity check for mass derivatives needs the same estimates using differentiated minors and the nonzero source contact terms. Derivative bounds are **not needed for the six values alone**.

Given (1)–(3), the exponential difference inequality |e^(−s)−e^(−t)|≤|s−t|e^(−min(s,t)) gives the annulus integrand error bounded by

$$
 (r+q) e^{-\kappa(|v|^2+|y|^2)}
 (C_f W^p+C_E M_f W^{p+4}).
$$

All angular factors remain inside known finite chart moment bounds. The key improvement over a bare dominated convergence assertion is explicit radial integration:

$$
 \int_{\sqrt g}^{r_0}(r+g/r^2)\,\frac{dr}{r}
   =r_0-\sqrt g+\tfrac12-\frac{g}{2r_0^2}<r_0+\tfrac12.
$$

Two domain errors also have finite radial cost:

- The exact longest-row requirement is u_i²+q²|v_i|²≤1 for each non-longest row. For fixed v, the excluded longitudinal cube volume is at most 8q²Σ_i|v_i|²: if q²|v_i|²≤1 use 1−sqrt(1−x)≤x and a union bound; if it exceeds one the upper bound already covers the whole cube. Thus the domain error costs a Gaussian moment times ∫q² dr/r<1/4.
- A restriction |Y|≤ρ_y excludes |y|>ρ_y/g from the limiting integral; Markov's bound gives an extra factor (g/ρ_y)²|y|². The radial integral of its prefactor is bounded by g²L/(2ρ_y²), itself ≤1/(4eρ_y²) for 0<g<1. More complicated chart boundary partitions require separately verified domain bounds.

Finally ∫dr/r=(L/2)+log r_0, so comparison to the full leading coefficient pays the explicit finite term |log r_0| times its positive or absolute Gaussian moment. The constant-radius near and far regular-flat neighborhoods, the r<√g cone core, and the off-flat chart complement contribute finite constants after the **unlogged** factors g^(d+6) or g^(d+8) are stripped, provided their compact estimates are quantified. For source insertions, the global quadratic plaquette comparison |A_j|≤C_j S_W times the appropriate bounded full-minor coefficients gives the extra g² via S e^(−S/g²)≤(2/e)g² e^(−S/(2g²)), as in the pinned proof.

Combining all these constants into M_Z and M_j (absolute unlogged errors for numerator/denominator), the above route gives the conditional explicit estimate

$$
 u\le M_Z/(L z_{0,\min}),\qquad
 v\le \max_j M_j/(L z_{0,\min}).
$$

Thus a future fully quantified supplier would get an honest finite-g criterion: choose g below the chart thresholds and log(1/g) at least max(8122 M_Z, 40 max_j M_j)/z_{0,min}. This permits arbitrarily bad fixed-period volume constants but asserts no rate uniform as N grows. It does not assume passage to the simultaneously running coupling.

## The exact non-numerical step that remains

The source's proof already says to truncate the log variable λ away from both endpoints, apply Gaussian domination, and exhaust the truncation. It gives **unnamed** C_N over fixed regular compact patches and over the core, and asserts a strictly positive action minimum off the flat neighborhoods. Those facts plus compact smoothness give qualitative convergence; neither the checked PR81 code nor its compact source proofs export any C_E, M_f, C_f, r_0/ρ_y, numeric regular-flat gap, rooted density derivative norm, or off-flat minimum on a full quantified cover. Therefore the correction bounds above are a supplier formula, not a measured finite-g interval.

The first actionable missing numbers are: (i) a positive exact coordinate radius and verified overlapping-coverage multiplicity for the actual rooted exponential chart, with min lower energy on its complement outside explicitly covered regular flats; (ii) maximal third derivatives of action and first derivatives of the actual rooted density / Pfaffian-minor products on that same radius, providing C_E,C_f; (iii) explicit compact regular-flat cover away from the sixteen center neighborhoods with normal Hessian and Haar-density bounds, supplying the nonlog constants; (iv) a common vacuum-relative enclosure for all six source polynomials. A sharper rate would reduce numerical burden but not remove any of these physical coverage and sign obligations. Without them, neither a numerical finite positive g, nor terminal B, is certified here.
