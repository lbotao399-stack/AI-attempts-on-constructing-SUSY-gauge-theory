# Exact periodic first-step Wilson stationary quartic, including nonlinear noise

Primary November PDF blob 693327be07b624cd7c98344da10f6c6bab533fbb, commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02, §7.1 literal rooted frames and nearest-group mean, (8.2)-(8.3) filters, (8.35) rooted linear derivative, (9.22) stationary value, Lemma16.1 exact top Wilson action. This is a genuinely periodic finite real probe of the first classical step (no local-density telescoping ambiguity), in the original SU2 unit quaternion angular convention. It is not the h_E trace, the full actual selected delayed history, or physical operator normalization.

Take a periodic coarse torus with even side n large enough for the actual patch and size requirements, constant Cartan direction e and outer coarse field \(\eta\,e(-1)^{y_j}\) on i-bonds, zero on all k≠i, i≠j. Set L=3,J=6 as in prior structural fixtures; allow the actual classical noise coefficient κ>0 symbolically and evaluate the exact finite fixture κ=1 (permitted by the kernel, not evidence of selected schedule values). For example n≥64 even makes the patch fit without winding; the per-cell result below is independent of even n. If other size requirements impose a larger n, choose it. The intermediate fine field depends only on x_j. The original quadratic gradient correction is irrelevant for this transverse representative: the original linear rooted predictor has only i-bond output by i-reflection plus Cartan color inversion. Its transpose follows from the actual line means and the same rooted gauge identity, or from the standard transverse stationary symbol. In the latter, all aliases in the other three axes vanish due to the centered L-block filter at their exact zeros.

At coarse p_j=π the three fine aliases have p_j=π/3,π,−π/3. They are periodic on the actual fine torus of side nL. Their Maxwell multipliers are 1,4,1 and their line-mean multipliers are Q_a=3(2/3)^6 and Q_b=3(−1/3)^6. Define
\[
 G=L^{-4}(2Q_a^2+Q_b^2/4),\qquad K=(\kappa^{-1}+G)^{-1},
 \quad a=L^{-4}K Q_a,\quad b=L^{-4}K Q_b/4.
\]
These are the actual proximal stationary quadratic solution and coarse quadratic stiffness in the standard counting. In particular the fine stationary linear angular field per unit eta is
\[
 u(x)=2a\cos(\pi x_j/3)+b(-1)^{x_j}.
\]
One can independently verify the linear equation: the fine energy row for alias q is Δ(q)u_q, the derivative of the penalty is κL^-4 Q_q (m−1) with m=2Q_a a+Q_b b=GK; since κ(1−m)=K the rows cancel exactly. All other colors and vector directions vanish by covariance and transverse projection. Fine relative tree gauge can be imposed by actual root-preserving transformations; the stationary value is independent of that representative in (9.22).

The complete classical cubic exchange vanishes on this probe because the invariant covector f_B is parallel to e by the Cartan stabilizer and the Cartan restriction of the full cubic homogeneous joint action vanishes by conjugation taking e→−e. In a covariant chart all its tangent components therefore vanish at the linear stationary Cartan field. Equivalently the exact Cartan-restricted stationary field is odd in eta in the compatible Cartan angle chart, so there is no quadratic response and the stationary quartic equals the direct P4 evaluated on the linear field. This claim is about the actual full top Wilson action including its initialized classical remainder, not a truncated modified metric action.

At the root y=0, the two actual weighted-minimizing endpoint frames cancel for the i-bond as before, because the fine field is translation invariant in i and the strict branch holds near eta=0. The non-i coarse bonds have identity predictor exactly by i reflection plus Cartan inversion. Thus let Y have the exact J-fold centered L-block law, V=Lu(Y). The nonlinear predictor angle is
\[
 \arg E e^{i\eta V}=\eta m-\tfrac16\eta^3 c_3+O(\eta^5),
 \quad m=EV,\quad c_3=E(V-m)^3 .
\]
This follows by the elementary logarithm through order three, with the branch positive at eta=0. The original noise chord action for this bond is κ(1−cos(eta−arg E...)). Its quartic coefficient is exactly
\[
 P_{4,\rm noise}=\kappa[-(m-1)c_3/6-(m-1)^4/24].
\]
At every root with y_j odd the fine field and external coarse angle change sign, so the quartic density is the same. All actual fine Wilson plaquettes except the ij-angle differences vanish. Their direct quartic coefficient per coarse cell is
\[
 P_{4,\rm Wilson}=-L^3/24\sum_{x_j=-(L-1)/2}^{(L-1)/2}
 (u(x_j+1)-u(x_j))^4.
\]
The actual total stationary output quartic per cell on this finite periodic field is their sum; no exchange or arbitrary local representative remains. The original counting over the n⁴ coarse cells divides out exactly. In particular this is a truly translation-summed periodic stationary coefficient, stronger than the earlier polynomial-direction local density value, though it is a different probe.

For κ=1 all values are rational because cos(kπ/3) lies in {±1,±1/2}. The exact program independently enumerates the 3^6 smoothing convolution by its integer multiplicities:
\[
 K=2125764/2129405,\quad
 a=6912/2129405,\quad b=27/2129405,\quad m=3641/2129405,\quad m-1=-K,
\]
\[
 c_3=-4557203065568/9655500895509105125,
\]
\[
 P_{4,\rm noise}=-850843674076343017558176/20560471884401565998700625,
\]
\[
 P_{4,\rm Wilson}=-45745237548066006/20560471884401565998700625.
\]
The total lies in the directed rational enclosure (-0.041382500,-0.041382499), with strict negative generated noise coefficient and nonzero Wilson term. The nonlinear phase third cumulant is strictly nonzero; its contribution and direct chord quartic have the same negative sign because m-1<0 and c3<0. Thus this is not merely the flat approximation to the penalty, and one can check the phase contribution independently. This is a full first-step stationary quartic coefficient for the one exact real Fourier mode, not the trace on the raw E mirror clover source and not the multilevel classical Hessian. The fixture L3,J6,κ1 need not satisfy the full eventual large-ratio delay book; the computation is exact for the literal finite classical kernel and Wilson input, and the symbolic expression preserves κ. It neither gives a physical marked fit nor establishes the sign of the stationary mixed Hessian contraction required for that fit.

## Independent audit
944_ward_math: narrow ACCEPT. Transverse aliases π/3,π,−π/3; Δ=(1,4,1); weights Q_a=3(2/3)^6,Q_b=3(−1/3)^6 and actual L^-4 transpose, stationary m=GK and κ(1−m)=K correct. Actual Cartan frame cancellation, odd phase logarithm cumulant and noise sign correct. Literal periodic summed Wilson cells count L³. Independent checker PASS10 exact fraction. Full first-step one periodic mode only, no selected schedule or physical h_E.
