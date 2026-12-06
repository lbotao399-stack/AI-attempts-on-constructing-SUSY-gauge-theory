# C07: native thermal-cap radial Hessian budget and centered collar covariance

Keep the real undivided saturated signed source p of 09:42, including all physical source, contact and overlap dependence. Work at fixed exterior for one actual six-staple link. Let c=S/|S|, use q=c exp(θ ξ), ξ∈S², with staple deviations δ=max_i |b_i| as in 09:42. For e.g. fixed K>0 and large β take an exterior satisfying δ≤K/√β with all a_i>0 and take θ_*=K/√β. The entire actual ball is inside the strictly positive collar, and |S| is bounded above and below. The claim localizes to this ball without asserting that its complement is small on the physical law.

## An exact positive radial Hessian transport

Write W(θ,ξ) for the entire affected collar and bar for the unit-sphere average, and let μ on θ∈[0,θ_*] have the actual gauge-cap radial density proportional to e^{κ cosθ} bar W(θ) sin²θ, κ=β|S|. This retains the whole genuine conditional radial mass, including angular mean of the collar. Define
\[
 B(s)=\sin^2s\int_s^{\theta_*}(\cot s-\cot\theta)\,d\mu(\theta)\ge0.
\]
Use the intrinsic Laplace–Beltrami operator Δ on the unit quaternion S³ (positive second-derivative convention). For the smooth actual raw p on the admitted ball,
\[
 \mathbb E_{\mathrm{cap,gauge}}p-p(c)
   =\int_0^{\theta_*} B(s)\overline{\Delta p}(s)\,ds
    +\int_0^{\theta_*}
       \frac{\operatorname{Cov}_{\sigma}(W,p)(\theta)}
            {\overline W(\theta)}\,d\mu(\theta).
\tag{1}
\]
In fact (\sin²θ bar p′)′=sin²θ overline{Δp}: the angular Laplacian integrates to zero in geodesic polar coordinates. Integrating from zero twice gives the Green kernel \sin²s(\cot s-\cotθ); Fubini gives (1). All derivatives are of the literal raw source and the metric of the true link. No inverse/Pf ratio, no assumed nonzero sign, and no fourth derivative are needed. The coefficient mass is exact:
\[
 \int_0^{\theta_*} B(s)ds
 =\int \frac{1-\theta\cot\theta}{2}\,d\mu(\theta)
 \asymp_K\beta^{-1}.
\]
The inner expression is the unique radial regular solution vanishing at zero of Δu=1, checked by differentiating sin²θ u′=(θ−sinθ cosθ)/2. The mass comparison uses μ density comparable to s²/θ_*³: κ(1−cosθ_*) is bounded and the actual \bar W stays uniformly bounded above/below on the whole ball.

Crucially the Hessian average can be bounded in conditional norms of the **original gauge-cap law**:
\[
 \left|\int B(s)\overline{\Delta p}(s)\,ds\right|
 \le C_{K,q}\beta^{-1}\|\Delta p\|_{L^q(\mathrm{cap,gauge})},\qquad q>3/2.
\tag{2}
\]
Indeed writing m(s)=dμ/ds, the actual density comparison and \cot s-\cotθ≤C/s give B(s)/m(s)≤C_K θ_*³/s. Its L^v(μ) norm is ≤C_{K,v} θ_*² for 1≤v<3, and angular Haar L^q at radius is equivalent to the true angular collar law because the collar ratio is uniformly bounded. Use Hölder with conjugates v,q (also q=∞). For s≤θ_*/4, integrating θ∈[θ_*/2,θ_*] gives the reverse lower bound B(s)/m(s)≥c_K θ_*³/s. Thus the kernel is not in L³(μ); replacing the Hessian by a generic L¹ budget, or invoking ordinary endpoint L^{3/2} Hölder, breaks at the center. This describes the precise loss for this supplier, not a necessity for the actual source whose derivatives are not arbitrary.

## The normalized collar bias is a covariance, not isotropic quadratic error

At each radius split W and p into even and odd parts under ξ↦−ξ. The exact covariance equals bar[(W_e−bar W)(p_e−bar p)]+bar[W_o p_o]. The 09:42 collar expansion bounds |W_o|/\bar W≤C sinθ δ³ and |W_e−\bar W|/\bar W≤C sin²θ δ². The constant isotropic collar curvature has disappeared from this normalized comparison. Thus retain the stronger cost C[θδ³ Eσ|p_o|+θ²δ² Eσ|p_e−bar p|], or use actual first/second derivatives along the physical radial geodesic:
\[
 E_\sigma |p_o| \le\int_0^\theta E_\sigma|\nabla p(s)|\,ds,\qquad
 E_\sigma |p_e-\overline p|
 \le 2\int_0^\theta(\theta-s)E_\sigma|\nabla^2p(s)|\,ds.
\]
These identities/inequalities are the first and second integral Taylor formula along ± directions, followed by parity and subtraction of the mean; ∇² is the intrinsic covariant Hessian. In particular the collar term on the cap is bounded by O_K(β^{-5/2}) times the raw first derivative supremum plus O_K(β^{-3}) times the raw Hessian supremum. Alternatively use the angular finite differences directly, retaining the node-safe absolute bounds. This gains more than the O(β^-2) direct collar comparison when genuine source regularity is available. It does not replace actual angular transport by Ward clover harmonics and does not imply the Hessian, center value or signed ambient source are small.

Equations (1)–(2) aggregate over arbitrary retained thermal exteriors by integrating with their genuine outside-link factors and actual unnormalized gauge-cap masses; constants are uniform. The signed full numerator still has the complementary cap/exterior part. To use this conditional result on C07, bound the literal Δp (or its signed B-kernel mean) in original absolute-source units, control p(c), and handle exceptional fields in the original mark-weighted law. No gate or score is claimed.

The radial weight is nevertheless at the Lorentz endpoint: μ{B/m>t}≤C min(1,(θ_*²/t)³), so its weak L³(μ) norm is O_K(β⁻¹). By the rearrangement form of Hölder (or direct integration of the bound on its decreasing rearrangement), the right side of (2) also holds with L^{3/2,1} for the radial angular average of |Δp|. Plain L^{3/2} is not sufficient as an abstract dual estimate. The replay companion checks 6,060 exact S³ radial generator, constant forcing and parity algebra identities; the analytic law/error bounds are not fixture inferences.
