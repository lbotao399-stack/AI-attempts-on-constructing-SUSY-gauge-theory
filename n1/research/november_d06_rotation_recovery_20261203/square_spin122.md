# Candidate for R122 independent review: every intermediate spin really occurs in a repeated elementary Wilson path

Original R121 input PR #303 / Issue #300, head 07dd3c7a5f78a164b0e4d498e0819affc06e94b1. This is **not part of the frozen R121 result**, not independently reviewed, and not a Wilson-thermal-measure or complete-source lower bound. It identifies an explicit genuine gauge coefficient of the accepted spatial nonbacktracking expansion. It does not open D05, D10 or a route change.

Let a nonbacktracking path wind d times around one elementary spatial plaquette. Its adjoint coefficient is Ad(P)^d for the actual SU(2) plaquette holonomy P. Write P=(cos θ, n sin θ) in real unit quaternions. Choose the traceless diagonal color component
\[
H_d=(\operatorname{Ad}(P)^d)_{33}-\tfrac13\operatorname{tr}(\operatorname{Ad}(P)^d)
   =(n_3^2-\tfrac13)(1-\cos(2d\theta)).
\]
At θ=0,π take the continuous value. For integer j≥1 define the real test
\[
  Y_j=(n_3^2-\tfrac13)\sin^2\theta\ C_{2j-2}^{(3)}(\cos\theta).
\]
This is pure SU(2) coefficient spin j: the angular function on S² has spherical degree l=2; on S³ the regular radial harmonic of total degree k=l+m is (sin θ)^l C_m^{(l+1)}(cos θ). One can check directly using Δ=∂²_θ+2cotθ∂_θ+csc²θ Δ_{S²}, the Gegenbauer equation (1−x²)y''−7xy'+m(m+6)y=0 and l(l+1)=6. The Laplacian eigenvalue is −(m+2)(m+4)=−4j(j+1), exactly the integral spin-j block. A matrix coefficient in a single P variable composes with left/right multiplication and inversion on any of its four constituent links, preserving that same spin in EACH link. Product Haar on the four links sends P to Haar, but this use of Haar is only the exact coefficient projection. No four physically independent thermal links are being presumed.

For 1≤j≤d−2 one gets an exact d- and j-INDEPENDENT overlap, despite the raw word's d visits to each link:
\[
 \langle H_d,Y_j\rangle_{L^2({\rm Haar})}=1/15 .
\]
Indeed the sphere-axis angular variance is E[(n₃²−1/3)²]=1/5−1/9=4/45. The normalized SU(2) radial measure is (2/π)sin²θ dθ. The product sin⁴θ C_{2j−2}^{(3)}(cosθ) has no cosine mode above 2j+2<2d, so the oscillatory factor integrates to zero. For its constant term use $C_n^{(3)}-C_{n-2}^{(3)}=(n+2)C_n^{(2)}/2$, with negative indices zero, from the generating functions. For even n the C₀^(2) coefficient is exactly one. Orthogonality against the sin⁴θ measure then gives ∫₀^π sin⁴θ C_{2j−2}^{(3)}(cosθ)dθ=3π/8. This yields (4/45)(3/4)=1/15.

The unnormalized tensor test's norm is explicitly
\[
 \|Y_j\|^2=\tfrac4{45}\tfrac1{64}(2j-1)(2j)(2j+2)(2j+3).
\]
For m=2j−2 this is the usual Gegenbauer norm with sin⁶θ weight: ∫₀^π sin⁶θ (C_m^{(3)})²dθ = π(m+1)(m+2)(m+4)(m+5)/128. Alternatively use integration by parts in the Gegenbauer Sturm–Liouville equation to obtain orthogonality and the three-term recurrence to propagate squared norms from ∫sin⁶θ=5π/16. The ratio h_{m+1}/h_m=(m+6)(m+3)/((m+1)(m+4)). Therefore the genuine single-plaquette spin-j projected H_d has Haar norm at least
\[
 \frac{4/\sqrt5}{\sqrt{(2j-1)(2j)(2j+2)(2j+3)}} .
\]
Along d∝β this includes growing j∼√β inside R121's priced subsource even when raw revisit is linear in β. It also illustrates the limit: j∝d (up to d−2) can carry polynomial, not necessarily exponentially small, norm in the normalized *path coefficient*; its overall path still carries its hopping weight s^{4d}. The full contracted chronological V sums many signed/weighted terms and the physical law is not Haar. Nothing here asserts failure of a Wilson estimate or nonnegligible physical covariance.

Independent-review target: run verify_square_spin122.py and reproduce the S³ harmonic identification and norm/overlap independently. The script uses Laurent polynomial coefficient arithmetic, not floating samples: the generating function of C_m^(3) is (1−te^{iθ})^−3(1−te^{−iθ})^−3. Production R121 files unchanged.
