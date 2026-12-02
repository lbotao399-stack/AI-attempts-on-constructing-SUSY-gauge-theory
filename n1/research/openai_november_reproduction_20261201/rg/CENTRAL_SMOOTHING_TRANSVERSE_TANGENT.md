# Central smoothing gives a second-order transverse tangent bound

Use the literal native predictor \(Q(U)\) including its tag law, and smooth it by independent central Wilson noise \(W_e\) of density proportional to \(e^{\kappa\operatorname{Re}W_e}\) on each fine edge in the predictor stencil. Set
\[
 \Phi_\kappa(U)=\operatorname{normalize}_{\mathbb H}\mathbb E\,Q((W_eU_e)).
\]
When tags are needed, average them in the quaternion expectation. This is a background-covariant positive smoothing comparator, not the actual interacting gauge body after fermion integration. Its constant transport normalization follows from [the exact background Ward identity](BACKGROUND_WARD_TANGENT_NORMALIZATION.md). Assume the standard strict clean branches at the flat configuration, with the symmetric stencil and fixed step-three branch thresholds.

On a fixed small closed product ball in the noise variables and a smaller neighborhood of flat \(U\), the actual native \(Q\) has bounded derivatives of every fixed order: the selected frame is obtained by the strictly positive rooted Hessian, and the normalized quaternion predictor is smooth there. Cut the expectation off to this small product ball by a smooth, conjugation- and inversion-invariant cutoff equal to one on a smaller ball. In the retained integral use \(W_e=\exp X_e\); inversion gives mean zero and radial concentration gives \(\mathbb E|X_e|^2\le C/\kappa\). Taylor expansion after any fixed number of background derivatives yields \(O(\kappa^{-1})\) difference from the unsmoothed predictor. For the discarded integral, use Haar change of variables to differentiate the translated noise densities and cutoff rather than the bounded tag-summed \(Q\); the resulting fixed powers of \(\kappa\) multiply an exponentially small tail. The normalization is smooth and bounded away from zero uniformly near flat at large \(\kappa\). In particular the operator coefficients of \(D\Phi_\kappa-DQ\) are \(O(\kappa^{-1})\) on the finite stencil.

In midpoint phases their Fourier symbol difference \(S_\kappa(k)\) is even under total inversion and vanishes at \(k=0\) by background gauge covariance. Bounded second derivatives of the symbol now give, uniformly on principal input momenta,
\[
 \|S_\kappa(k)\|\le C\kappa^{-1}|k|^2 .
\]
This is a quantitative literal pre-predictor smoothing estimate. Coefficients at order \(\kappa^{-1}\) can be obtained by differentiating the group Laplacian term \(\frac12(I-QQ^\mathsf{T})\sum_e\Delta_e Q\), in Lie coordinates with \(\operatorname{Re}(\exp X)=\cos |X|\). The coefficient is not evaluated here. The bound does not estimate the coefficient of the gauge-action Hessian.

As a separate exact example showing that covariance does not force the transverse quadratic jet to vanish, form the normalized quaternion mean of the bare **coarse** link and its six length-three \(\pm\nu\) coarse staples, each staple with weight \(s\in(0,1/6)\) and the straight path with weight \(1-6s\). For each color in the linearization the coarse averaging symbol is \(I-s(|d_3|^2I-d_3d_3^*)\): the two opposite staples in direction \(\nu\ne\mu\) give diagonal shift \(-s|d_{3,\nu}|^2\) and cross shift \(s d_{3,\mu}\overline{d_{3,\nu}}\). Multiplying the bare step symbol then gives the nonzero change
\[
 -27s(|k|^2 I-kk^\mathsf T)+O(|k|^4)
\]
near zero using \(T(0)=3I\) and midpoint symmetry. This example changes the comparator by adding paths; it is not a derivation of the literal Wilson noise coefficient. Merely multiplying the existing predicted link on the left by an independent central noise with positive scalar mean gives **zero** change after normalization.

If independent central noises of mean \(\rho I\) are placed on the **coarse** links first and the unnormalized straight-plus-staple mixture is averaged before its quaternion normalization, each straight term gets \(\rho\) and each staple term \(\rho^3\) (three distinct links on the compatible coarse stencil). The exact replacement of the weight is
\[
 s_\kappa=\frac{s\rho^2}{1-6s+6s\rho^2}.
\]
When \(0<\rho<1\), the tangent change relative to the noiseless staple predictor is \(+27(s-s_\kappa)(|k|^2I-kk^\mathsf T)+O(|k|^4)\), strictly positive in its transverse coefficient. The radial Wilson asymptotic \(\rho=1-3/(2\kappa)+O(\kappa^{-2})\) makes that coefficient \(81s(1-6s)/\kappa+O(\kappa^{-2})\). This explicitly computes a different noise-induced comparator; it does not assign this sign to literal pre-predictor smoothing.

For a shell with \(k_j\gtrsim\beta\) and Maxwell input covariance \(C/(\beta|k|^2)\), the literal symbol bound yields link covariance \(C/(\beta k_j^2)\) by the finite one-shell alias sum. Its curvature noise after \(r\) further linear shells costs \(C\beta^{-1/2}k_j^{-1}3^{-r}\) in RMS by the all-depth filter. Minkowski suffices, so no inter-shell independence is assumed in this comparator estimate.
