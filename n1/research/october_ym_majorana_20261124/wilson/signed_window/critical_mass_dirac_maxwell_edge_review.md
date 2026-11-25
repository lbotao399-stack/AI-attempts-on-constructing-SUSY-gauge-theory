# Review of the constrained Wilson Maxwell coefficient

Independent Codex review for Li Botao. In [the Dirac-constrained box estimate](critical_mass_dirac_maxwell_edge.md) all discarded terms are squared bond norms or squared Wilson rows; retaining only interior rows leaves the twelve-dimensional flat constant kernel and the Neumann gap to its complement. The expansion at fixed cube size is the Schur complement of this gapped block and agrees with minimizing the displayed first-order edge field over vertex corrections. Orientation reversal changes the common first-order gauge sign and leaves its covariance unchanged. The boundary row convention exactly implements the incoming and outgoing Wilson projectors.

The stationary minimizing gradient has finite variance by strict coercivity on the edge space. Removing modes near momentum zero supplies a legitimate stationary vertex potential and hence a restricted box upper trial. For the lower, the flux $J=s_*/2+L^*(\lambda Ls_*)$ is divergence free and centered. Truncation away from zero permits its representation as the divergence of a square-integrable two-cochain. Dropping outside plaquettes before taking its divergence gives a box flux orthogonal to *every* box gradient, including unrestricted boundary values. With $z_l$ on the retained Wilson rows and $y_l=J_l-L_{\rm int}^*z_l$, completing both squares gives the constants $-2\|y_l\|^2-\lambda^{-1}\|z_l\|^2$. On the interior this converges to the stationary dual value as the frequency cut is removed. The $O(l^3)$ boundary terms have bounded second moments at each fixed frequency cut. Testing the real and imaginary polarizations of a finite complex spin-color basis upgrades the convergence to full matrix norm.

In midpoint coordinates put $x_i=4\sin^2(k_i/2)$ and $X=2W=\sum_i x_i$. The additional cost over $12G_4(0)$ at infinite penalty is
$$
 4\int\frac{1}{D}\sum_{i\;\mathrm{axes}}
       (1-x_i/4)(1-x_i/X)\frac{d^4k}{(2\pi)^4}
 =4\int\left(\frac4D-\frac1X\right)\frac{d^4k}{(2\pi)^4}.
$$
Indeed $D=X+(X^2-\sum_i x_i^2)/4$. The color factor eight includes the adjoint rotation by twice the fundamental quaternion angle. The symmetric transverse covariance kills the antisymmetric spin product. The sum of the two costs is exactly $8G_4(0)+16\int D^{-1}d^4k/(2\pi)^4$, matching the specified one-loop bare displacement.

On the small right-singular subspace of $D_m$ the control of $D_0$ follows from the exact mass-square identity for positive $m$ and from the triangle inequality for negative $m$. The marked-site heat estimate applies after inserting the ordinary $W$ spectral projection and absorbing $2b/A$ of the rank, independently of the spin content of the low vectors. The pure strict-volume cost transfers to the original undivided comasses and the signed denominator. This proves the one-sided count at every strict coefficient below the one-loop value; existence of an isolated near-zero pair is compatible with it.
