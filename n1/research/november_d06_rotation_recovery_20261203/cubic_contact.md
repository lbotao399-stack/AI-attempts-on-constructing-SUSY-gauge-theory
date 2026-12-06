# Rotation of a local three-gluino equation-of-motion contact

## The original Wilson coefficient

Work on a four-dimensional rectangular lattice torus with each extent at least three sites. Keep the gauge links periodic and the adjoint Majorana field periodic in space and antiperiodic in time. Use a single lifted chart containing the test supports and their one-bond collars before and after the chosen rotation. The argument is local in this chart. Take Hermitian Euclidean gamma matrices, $\{\gamma_i,\gamma_j\}=2\delta_{ij}$, $C^T=-C$, and $C D=D^T C$ (transpose includes sites and colors). In the canonical dimensionless convention of the [complete Wilson operator, equation (2)](../november_majorana_transfer_20261201/simultaneous_spatial_tilt.md), the on-site spin block is $bI$, $b=m+4$. The bond $x\to x\pm ae_\mu$ has spin block $h_{\pm\mu}=-(I\mp\gamma_\mu)/2$ times adjoint parallel transport. A crossed AP cut contributes its prescribed minus sign. The anisotropic generalization below uses $h_{\pm\mu}=-(r_\mu I\mp v_\mu\gamma_\mu)/2$ and the corresponding actual $b$. Write $K=CD$. The gauge law in every expectation is the actual Wilson weight times the Berezin integral of $\exp(-\chi^T K\chi/2)$, normalized by its source-free integral $Z\ne0$.

Define $\eta=D\chi$, $\bar\eta=\eta^T C$ and two ordered local gauge singlets

$$
 X_{ijk}=\tfrac16\epsilon_{abc}\eta_i^a\eta_j^b\eta_k^c,\qquad
 \bar X_{lmn}=\tfrac16\epsilon_{def}\bar\eta_n^f\bar\eta_m^e\bar\eta_l^d.
$$

The normalized antisymmetric color tensor and reverse order at the second endpoint fix the sign. The spin indices of each are symmetric by fermion anticommutation. Let $V=\operatorname{Sym}^3(\mathbb C^4)$ with the induced Hilbert norm. For a lift $S$ of $R\in SO(4)$ we use $S\gamma(v)S^{-1}=\gamma(Rv)$ and $S^TCS=C$. The labels are $U=S^{\otimes3}|_V$ and its dual; the central lift $-1$ acts by $-1$ on each odd singlet. For a matrix test $F(x,y)$ dual to $X(x)\bar X(y)$ we write the bilinear trace pairing $\operatorname{tr}(K_{xy}F(x,y))$. Its rotated test is $F^S(x,y)=U F(R^{-1}x,R^{-1}y)U^{-1}$. These are the target source transformations. They require no continuous rotation map on the lattice links.

**Exact kernel.** In the spin trivialization of the lifted chart the signed normalized spin matrix $\langle X(x)\bar X(y)\rangle$ is

$$
 K_{xy}^{(3)}=\begin{cases}
 b^3 I_V &y=x,\\
 A_{\pm\mu}:= h_{\pm\mu}^{\otimes3}|_V &y=x\pm ae_\mu,\\
 0&\text{otherwise.}
 \end{cases} \tag{1}
$$

For an invertible background the elementary contraction of $\eta$ with $\bar\eta$ is $D K^{-1} D^T C=D$. Each contraction internal to one triple is proportional to $\delta^{ab}$ in color, since the on-site block of $D$ is color diagonal. Its epsilon contraction vanishes. Only three cross-contractions survive. The reverse order of $\bar X$ gives the determinant sign on a permutation. Against the two epsilons this cancels the sign of the permuted color indices and yields $6\det({\rm Ad}\,U_{xy})=6$ per permutation on one bond. Thus the spin matrix is $h^{\otimes3}$ times the spin symmetrizer, with overall factor $6\cdot 6/(6^2)=1$ on $V$. For on-site blocks the color transport is the identity. A seam sign cubes to the same sign. Distinct positive and negative neighbors are needed for this single-bond identity.

In undivided form (1) multiplies the original Pfaffian on each background. Both sides are polynomials in a scalar diagonal shift of $D$, and sufficiently large shifts are invertible. Evaluating the polynomial identity at zero shift proves it also at singular backgrounds. The dimension is $12$ times the number of sites, so $\operatorname{Pf}(-K)=\operatorname{Pf}(K)$ with one consistent orientation. Integrating both sides with the original gauge weight proves (1) even when the integrand changes sign. No inverse moment, smooth-field estimate, or lower bound on the average sign enters.

## Physical normalization and the offending first derivative

Give $\chi$ dimension $3/2$ and $D_{\rm phys}=D/a$. The engineering-normalized local cubic is $a^{-15/2}X$. The canonically scaled pair, with the usual two spacetime quadratures, consequently acts by

$$
 T_a(F)=a^4\sum_x a^{-11}\left[b^3\operatorname{tr} F(x,x)+\sum_{\mu,\sigma=\pm1}\operatorname{tr}(A_{\sigma\mu} F(x,x+\sigma ae_\mu))\right]. \tag{2}
$$

Equations (1) and (2) use the same lifted spin frame for the test and its rotation. The raw seam-coded components already give these formulas if both supports and their one-bond collars avoid the chosen AP cut. Otherwise let $s(x)\in\{\pm1\}$ be the transition from the lifted frame to the raw frame. On a nearest-neighbor bond in the chart, the raw kernel has block $\epsilon_{xy}A_{\sigma\mu}$ with $\epsilon_{xy}=s(x)s(y)$, equal to $-1$ across the temporal cut. Each cubic endpoint is odd. The raw dual tests are therefore $s(y)F(x,y)s(x)$ and $s(y)U F(R^{-1}x,R^{-1}y)U^{-1}s(x)$, with $F$ in the lifted frame. The bond and dual-test signs cancel in the trace. The jets below differentiate the smooth lifted test. The compact witnesses can be placed with their collars away from the cut.

Define the jet densities at the anchor, including the matrix trace,

$$
 J_jF(x)=\mathbf1_{j=0}\,b^3\operatorname{tr}F(x,x)
 +\frac1{j!}\sum_{\mu,\sigma}\sigma^j\operatorname{tr}(A_{\sigma\mu}\partial_{y_\mu}^j F(x,x)). \tag{3}
$$

The finite powers in (2) are $a^{j-11}$. In particular the coefficient of $\partial_{y_\mu}$ in $J_1$ at $r=v=1$ is

$$
 A_{+\mu}-A_{-\mu}=\tfrac14\left[\gamma_\mu^{(1)}+\gamma_\mu^{(2)}+\gamma_\mu^{(3)}+\gamma_\mu^{\otimes3}\right]\big|_V . \tag{4}
$$

The three single-gamma terms intertwine the vector rotation. The last term samples the four coordinate axes. Its directional tensor is $\sum_\mu e_\mu^{\otimes4}$. Its invariant projection is $(\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})/6$, by symmetry and a single trace in dimension four. The difference is symmetric and traceless. With anisotropic hopping the single-gamma terms have coefficients $r_\mu^2v_\mu/4$ and the triple-gamma term $v_\mu^3/4$. Also $J_0$ involves $b^3I+\sum A_{\sigma\mu}$, a matrix even for isotropic hopping. A single scalar subtraction cannot in general fix these source mixings.

Here is a fixed compact test that sees (4). Choose a unit positive eigenvector $u$ of $\gamma_0$, let $P$ be the projector onto $u^{\otimes3}$, and put $F(x,y)=\phi(x)\rho(y-x)(y-x)_0 P$. Take a smooth radial $\rho$ equal to one near zero and $\phi$ smooth radial, compactly supported, with integral one. Use the plane lift $S=(4I+3\gamma_1\gamma_0)/5$, for which $Re_0=(7e_0+24e_1)/25$. The one-spin expectations are $\langle u,\gamma_\mu u\rangle=\delta_{0\mu}$, by anticommutation. After simultaneous rotation of both the derivative and all three spin slots they become $(Re_0)_\mu$. Therefore the three single-gamma contributions stay fixed; the triple-gamma contribution to $J_1(F^S)-J_1(F)$ is

$$
 \frac14\left[(7/25)^4+(24/25)^4-1\right]\phi(x)
 =-\frac{14112}{390625}\,\phi(x). \tag{5}
$$

For all sufficiently small $a$ the relative test is exactly linear on every active bond. Thus the exact defect in (2) is $-(14112/390625)a^{-10}\,a^4\sum_x\phi(x)$. Thus this defect survives in a common lifted chart and is present on every gauge history in undivided form. It persists on physical tori of arbitrarily large size. This is an obstruction to omitting the anisotropic first-derivative contact in an engineering-normalized treatment. It does not obstruct a renormalization that pays the contact, or assert a nonzero separated excitation.

There is also a **finite** obstruction after subtraction of every power-divergent contact. Replace $(y-x)_0$ in this same test by $(y-x)_0^{11}$. All jets through order ten vanish. For a rotation taking $e_0$ to a unit vector $w$, (2) equals $a^4\sum_x\phi(x)$ times
\[
 \frac{3\sum_\mu w_\mu^{12}+\sum_\mu w_\mu^{14}}4 .
\]
Indeed the bond test contributes $(\pm aw_\mu)^{11}$ and the polarized odd coefficient in (4) is $(3w_\mu+w_\mu^3)/4$. The factor $a^{11}$ cancels the physical prefactor $a^{-11}$. The axis value is $1$, and $w=(1,1,1,1)/2$ gives $13/16384$. Such a rotation lies in $SO(4)$ (for instance left multiplication by the unit quaternion with these coordinates). The exact off-axis defect tends to $-16371/16384$, even though the test vanishes to order ten on the diagonal. It detects a genuinely necessary **finite** mixing coefficient at engineering order 11 in addition to the lower-order divergent mixings.

## A covariant contact prescription and its cutoff bound

For this pair fix a contact scheme. Remove the actual jets $J_0,\ldots,J_{10}$ with their powers in (2), and remove the non-invariant part of $J_{11}$. Let $J_{11}^\circ$ be the normalized Haar projection onto Spin-equivariant differential operators. Concretely $J_{11}^\circ F(x)=\int J_{11}(F^S)(Rx)\,dS$; these are finite-dimensional tensors averaged on a compact group. Set

$$
 T_a^{\rm ren}(F)=T_a(F)-a^4\sum_x\left[\sum_{j=0}^{10}a^{j-11}J_jF(x)+(J_{11}-J_{11}^\circ)F(x)\right]. \tag{6}
$$

All terms are local source contact counterterms for this ordered pair, with the first endpoint as the anchor. Compatibility with graded exchange and the Ward identities across the full hierarchy is a separate matching requirement. They use the actual bare coefficients, also at negative mass. The subtraction is a specified normalization of this EOM pair. Other source schemes must have their own matching, including finite non-invariant contact differences. A finite Spin-invariant contact can be added to the retained coefficient. General mixing with non-EOM operators introduces their full correlators and is outside (1).

Let the anchor projection of the support lie in a ball of radius $H$ about the rotation center (use coordinates centered there); both copies and halos must fit their chosen chart. Let $M_{12}(F)=\sup_{x,y,|v|=1}\|(v\cdot\nabla_y)^{12}F(x,y)\|_1$, with the matrix trace norm. Let $B=\sum_{\mu,\sigma}\|A_{\sigma\mu}\|_{\rm op}$, which is $8$ for isotropic Wilson hopping. Write $g=J_{11}^\circ F$, and $E_{4,s}=\sum_{k\in\mathbb Z^4\setminus0}|k|^{-2s}$ for integer $s>2$. Then

$$
 |T_a^{\rm ren}(F^S)-T_a^{\rm ren}(F)|
 \le \frac{2(2H+a)^4 B}{12!}\, a M_{12}(F)
 +2E_{4,s}\left(\frac a{2\pi}\right)^{2s}\|(-\Delta)^s g\|_{L^1}. \tag{7}
$$

Indeed one-dimensional Taylor expansion of $F(x,x+\sigma ae_\mu)$ has remainder bounded by $a^{12}M_{12}/12!$. The anchor count times $a^4$ is at most $(2H+a)^4$. This proves $|T_a^{\rm ren}(F)-a^4\sum_xg(x)|\le(2H+a)^4BaM_{12}/12!$. The projected density for $F^S$ is $g(R^{-1}x)$; its integral and Laplacian norm agree with those of $g$. Poisson summation on the lifted grid and integration by parts against each Fourier mode bound each quadrature error by $E_{4,s}(a/2\pi)^{2s}\|(-\Delta)^s g\|_1$. Translation of the grid origin introduces only unit phases. This proves (7) at finite cutoff for every rotation and admissible pair of chart supports. For fixed hopping coefficients the same proof gives the limiting contact $\int g$ directly for this one pair. If the coefficients run, convergence of the projected finite coefficient is needed to identify a limit. In the anisotropic generalization bound each $\|A_{\sigma\mu}\|$ by $[(|r_\mu|+|v_\mu|)/2]^3$. Bounded hopping coefficients give a uniform rate since $J_{11}$ involves only these coefficients. A chosen scalar wavefunction renormalization on each source multiplies the bound by the product of its moduli, with corresponding counterterms.

The order in (7) is sharp in the displayed scheme. For the isotropic action $h_{\pm\mu}$ is a negative rank-two projector, so $\operatorname{tr}_V A_{\pm\mu}=-\dim\operatorname{Sym}^3\mathbb C^2=-4$, while $\dim V=20$. Take $F(x,y)=\phi(x)\rho(y-x)[w\cdot(y-x)]^{12}I_V/20$ with the radial functions used above. All jets of orders at most eleven vanish. For sufficiently small $a$ the exact answer is $-(2/5)a\,(a^4\sum_x\phi(x))\sum_\mu w_\mu^{12}$. Rotating $w=e_0$ to $(e_0+e_1)/\sqrt2$ produces a defect of $+(31/80)a\,(a^4\sum_x\phi(x))$. A different order-twelve improvement would define a different cutoff prescription.

The three polynomial witnesses above also work with a finite sum of ordinary products of single-insertion tests. Replace $\rho(y-x)$ by a radial bump $\psi(y)$ equal to one on a fixed neighborhood of $\operatorname{supp}\phi$. All contributing samples and diagonal jets agree in the two prescriptions for sufficiently small $a$, before and after rotation. Expanding the scalar polynomial $[w\cdot(y-x)]^k$ gives $k+1$ terms separable in $x,y$. The spin projector separates in the two source indices, and $I_V$ is a finite sum of such projectors.

Formula (6) uses jets of the supplied smooth physical tests. If the finite generating prescription accepts only site samples, each $\partial_y^\alpha$, $|\alpha|=j\le11$, can instead be realized on a fixed local stencil. At each anchor use the product of degree-11 one-variable Lagrange interpolants with nodes $0,1,\ldots,11$ in each of four directions on the displacement grid. Differentiate the interpolating polynomial at zero and multiply by $a^{-j}$. Exactness for polynomials of total degree at most 11 and the multivariate Taylor remainder give an error bounded by $C_\alpha a^{12-j}M_{12}$, where $C_\alpha=\sum_{k\in\{0,\ldots,11\}^4}|w_{\alpha k}|\,|k|^{12}/12!$ with $w_{\alpha k}=[\partial_t^\alpha\prod_i\ell_{k_i}(t_i)]_{t=0}$. In (6) the factors $a^{j-11}$ make each implementation error $O(a)$. $j=0$ is exact even for unbounded $b$. The chart guard must include this larger stencil. This implementation changes the first constant in (7) by the sum of the explicit stencil costs.

The full normalized functional still has to control nonlocal angular response on the tuned trajectory, all source mixings and contact orders outside this EOM pair. Equation (7) uses no volume-limit input and does not construct the hierarchy in D10.
