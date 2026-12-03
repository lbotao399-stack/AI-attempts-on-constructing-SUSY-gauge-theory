# Uniform equal-time softened odd mass on the native near-pole strip

Combine [chart-free soft whitening](ODD_MASSIVE_DRESSER_CHART_FREE_SOFT_WHITENING.md) with the [native finite-cofactor reduced-coupling bound](RG_NONALIGNED_PAIR_COFACTOR_WEIGHTED_PREVALENCE.md) on its proven near-pole mass strip. This is a statement in the actual positive equal-time distribution \(\nu\), not the unsigned absolute-Pfaffian reference: a multiplication by the scalar spatial gauge observable \(f\) has coherent factor \(fF\), hence \(\nu(f)=\operatorname{Tr}(fT^N)/\operatorname{Tr}T^N\), exactly its normalized signed path integral. For a spatial plaquette deficit \(D_p=1-\operatorname{ReTr}(U_p)/2\), the reduced-coupling integral bound before equation (2) in [separated center Ward covariance](../majorana_elimination/separated_center_ward_covariance.md) permits a single changed face. Choose \(\lambda=1/2\) and bound the absolute Pfaffian by its clipped envelope. In the original physical partition units this gives \(E_\nu e^{\beta D_p/2}\le8\,2^{3/2}\), hence \(E_\nu D_p^j\lesssim_j\beta^{-j}\) for each fixed order. This does not assert the bound outside the proven normalization strip.

In a spatial box of diameter \(O(L)\) choose tree transport from its lower corner in a fixed coordinate-axis order. In this gauge a nearest-neighbor link differs from identity by a product of at most \(CL\) conjugated plaquettes: commute its final coordinate step across the higher-coordinate suffix of the tree path. Use the elementary product telescoping inequality and Cauchy–Schwarz:
\[
 E_\nu\|I-R_e\|^2\le C\,|S_e|\sum_{p\in S_e} E_\nu D_p
 \le CL^2/\beta .
\]
No independence is invoked. Choose a smooth bump of radius \(O(L)\) with \(\chi(a)=1\) and use this tree gauge for the local trial \(B_a v=(\Delta_R+L^{-2})(\chi v)\), \(v\in\mathbb R^3\). Its squared Hilbert–Schmidt norm \(X_a\) satisfies \(E_\nu X_a\le C(L^{-1}+L^5/\beta)\): the flat bump costs \(O(L^{-4})\) squared per site and at most six bond errors per site cost \(O(L^2/\beta)\); the bump support has volume \(O(L^3)\). Extension by zero uses a padded box, so bonds touching the bump are covered by the same construction. The root color frame is arbitrary and does not change these norms.

For every unit color \(v\), \(1=\langle K\delta_{a,v},B_a v\rangle\), so \(M_a=K^2(a,a)\succeq X_a^{-1}I\). The softened squared Clifford mass therefore satisfies
\[
 E_\nu\det[M_a(M_a+\eta LI)^{-1}]
 \ge E_\nu(1+\eta L X_a)^{-3}
 \ge (1+\eta L E_\nu X_a)^{-3}\ge c_\eta>0
\]
for \(1\le L\le c\beta^{1/6}\) within the spatial extent, by convex Jensen. Together with the earlier kinetic estimate this gives one explicit family with a constant native equal-time mass and bounded mean squared kinetic gradient on the strip. It does not supply the two unequal AP powers, the tuned critical history, or nonzero separated odd propagation in the continuum. No X3 closure.

## Larger spatial scale from a finite-box Coulomb minimum

Minimize \(E_R=\sum_{e\ \mathrm{in\ box}}\|I-R_e^g\|_F^2\) over site frames in \(\mathrm{SO}(3)\); this minimum exists by compactness. The tree competitor gives \(E_R\le B=C L\sum_e\sum_{p\in S_e} D_p\), with \(E_\nu B\lesssim L^5/\beta\) and \(E_\nu B^2\lesssim L^{10}/\beta^2\) by weighted Cauchy–Schwarz and the single-face second moment. At interior vertices the site variation forces \(\sum_y(R_{xy}-R_{xy}^{\mathsf T})=0\). Therefore \(\sum_y(I-R_{xy})=\tfrac12\sum_y(I-R_{xy})^\mathsf T(I-R_{xy})\). Expand the covariant Laplacian of the bump in this gauge: the derivative of the bump costs \(L^{-2}E_R\) in squared norm, and the quadratic divergence term costs \(E_R^2\). With a collar placing the whole relevant bump support in the interior this gives \(E_\nu X_a\lesssim L^{-1}+L^3/\beta+L^{10}/\beta^2\). More precisely use \(C[L^{-1}+L^{-2}B+B^2]\) on the right of the pointwise bound on \(X_a\); it is gauge invariant and does not need a measurable choice among minimizers. The same Jensen step now gives constant softened mass for \(L\lesssim\beta^{2/11}\), on the same strip and still at equal time.

On a native event of probability at least one-half, Markov's inequality also gives \(M_a\succeq c L I\). For the covariant **spatial Laplacian** spectral matrix \(E_a([0,u])\) at site \(a\), scalar heat domination gives \(E_a([0,u])\preceq C(u^{3/2}+N^{-3})I\). A dyadic sum gives the contribution of \(\lambda>A/L^2\) to \(M_a\) at most \(CL/\sqrt A\) when \(A/L^2\ge N^{-2}\); if this threshold exceeds the spectrum the tail is zero. Choose \(A\) sufficiently large and use \(K^2\le L^4\) to obtain \(E_a([0,A/L^2])\succeq c' L^{-3}I\) on the event, hence an expected determinant lower bound \(c''L^{-9}\). This is not a statement about the spectrum of the physical transfer in the odd sector.
