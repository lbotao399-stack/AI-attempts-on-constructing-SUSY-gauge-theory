# R97 addendum: a uniformly bounded Gaussian quadratic high proxy

Original all-AP Wilson–Majorana D06, Issue #300 / PR #303, operator Renko6626, native Dot Astra only. Companion to immutable chiral_coefficient_candidate.md (Git 7141bf2bc9a7e1cfe07630c6cf3482fe2e72515b, SHA256 770ec23667969b47c16b33cda6679817e7a79828c30f801e80ddc613e2866b01); inherit all definitions, numerical source pins, AP lift, scopes, and signed-fan convention. Q is exactly R96 high_filter_candidate.md (4), not a replacement Gaussian mark. Let F^G be the common infinite oriented face/color centered Gaussian family with covariance 4P, P the orthogonal staggered Maxwell curl projection, taken on the lifted faces. Then
```
                      ||Q(F^G)||₂ ≤ C [1+|m| R].                      (G1)
```
This bound is for the *uncentered* deterministic quadratic and involves no lower bound or claim of capture of a nonzero variance.

The rooted fan S_e of an edge based at z is the sum of at most three width-one strips with bounded face multiplicity and total area ≤C(1+|z|). Therefore its squared counting ℓ² norm (including orientation signs) is ≤C(1+|z|). By 0≤P≤I and the scalar Gaussian fourth moment, each color coordinate F^G(S_e) has L4 norm ≤C(1+|z|)^{1/2}. For two such coordinates, not presumed independent, bound their product's L2 by the two L4 norms. For the one-edge first/contact Born term the sum of the |c_e| times the L2 fan square is ≤CΣ_z k6(z)(1+|z|)≤C in four dimensions.

For the second Born term apply the exact sign-of-resolvent, chirality, and oriented-hop decompositions of the companion note before applying Minkowski: orientation reversal uses the same Gaussian variable F^G(S_e), so adjacent kernel differences do not differentiate its random coefficient. Accordingly the base pair weights for L2 are k_(5/2)(z) k3(z−w) k_(5/2)(w), z,w in a ball of radius D=CR about root 0. One line improves by one power or weakens by one power with a prefactor |m|. There are no growing color or orientation multiplicities.

* Exterior improvement: k3*k_(5/2)≤C k_(3/2), hence summing with the improved k_(7/2) costs Σ k5<∞. Exterior mass: pair k_(3/2) with k_(3/2), giving Σ_{|z|≤D} k3(z)≤CD.
* Interior improvement: k4*k_(5/2)(z)≤C k_(5/2)(z) log(2+|z|). For d=|z|≥2 sum |y|≤d/2 using the critical k4 mass O(log d); on |z−y|≤d/2 use O(d⁻⁴) times O(d^{3/2}); on the remaining region through 2d use O(d⁴)d^{−13/2}, and exterior dyadic annuli are geometrically summable. For bounded d the convolution is finite. This leaves Σ_z k5(z)log(2+|z|)<∞. Interior mass: k2*k_(5/2)≤C k_(1/2); summation of k_(5/2) k_(1/2)=k3 up to D then costs O(D).

Here noncritical convolutions use 0<b,c<4<b+c on ℤ⁴ and positive truncation; no massless convolution at an invalid exponent is invoked. These calculations prove (G1), including a possible |m| term on any of the three lines.

**Actual-field consequence at proven truncation parameters.** If all the rooted faces lie in a common chart of radius C L, L=⌊β^{1/4}⌋, the R95 four-component Maxwell recurrence before expectations (501831e0ab5fa1987532bb0e93731e3199a712a7, eq. (8), fourth-moment iteration) gives for every ordered four actual face/color coordinates, repetitions permitted, absolute error at most Cβ^{-1/8} compared with the corresponding Gaussian joint fourth moment. Expand the square of the *same real polynomial* Q in the improved coefficients of the companion. Thus
```
 |E_{μ_r} Q(F)² − E Q(F^G)²|
      ≤ C β^{-1/8}[log²(2+R)+|m|R²]².
```
In particular on the strict schedule |m|≤C/β, R=⌈β^γ log²(2+β)⌉, 0<γ<1/4, the right side vanishes, |m|R vanishes, and ||Q(F)||₂≤C. This is a deterministic-plus-positive-gauge-law bound, not an L² norm in a signed measure. To pass to actual β(q_τ−s_τ) at any chosen γ also requires a separate proof of an L²-bounded microscopic replacement error ||β(q_τ−s_τ)−Q(F)||₂ at that γ. The addendum gives neither that Taylor estimate nor a physical low-source or H3 statement. If such an o(1) error holds for all fixed γ<1/5, then the actual uncentered high observable has uniform L² norm at each such fixed γ by the triangle inequality.
