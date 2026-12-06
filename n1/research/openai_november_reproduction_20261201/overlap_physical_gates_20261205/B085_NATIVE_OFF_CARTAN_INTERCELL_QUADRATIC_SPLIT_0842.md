# Native intercell off-Cartan quadratic splitting with unchanged actual terminal

Take the literal bare adjoint AP half-overlap \(D=(1+X(X^\dagger X)^{-1/2})/2\) at Wilson mass \(-1\), \(D_m=m+(1-m)D\), and actual \(F_m=D_m+\tau P_U\), \(P_U=Q_U^\dagger Q_U\), \(H=\Gamma F_m\). Use the genuine flat adjoint \(\pi\) temporal seam about \(e_3\), so the seam acts as \(\operatorname{diag}(-1,-1,1)\) on real color. Keep the original nonwrapping canonical cells of side \(b\), where \(b\ge3\) divides \(n\). Let \(\omega\) be the neutral fine AP frequency nearest \(\pi\), taking \(\omega=\pi\) at odd \(n\) and \(\omega=\pi-\pi/n\) at even \(n\). Take \(q=2\pi j/b\) with the integer \(j\) nearest \(b/4\), so \(q\in[\pi/3,2\pi/3]\) for canonical odd \(b=3^k\). Vary only genuine spatial direction-1 links at \(x_1=b-1\bmod b\), by fundamental angles half those in this actual adjoint perturbation:
\[
 U_1(x;\eta)=\exp_{\rm adj}\{\eta\cos(\omega x_0)\cos(qx_2)(e_1\times\cdot)\}.
\]
All other links are as in the flat chart. The profile is defined on the actual finite set of time slices; its AP extension reconciles with the adjoint seam (conjugation by that seam flips the perturbing generator). The original gauge field itself always lives on the physical periodic link lattice. The changed spatial bonds cross terminal cells, so no nested internal path uses them: **the actual** \(Q_U=Q_0\) and \(P_U=P_0\) for every field on this chart, not just at the center or at second order. At small real \(\eta\) the field is strictly admitted, is nonflat, and respects genuine AP fermionic boundaries. The orientation of the true seam is unaltered. No assumption on parity of \(n/b\) is needed.

## Nonzero actual first-return tile, whose native terminal is zero by geometry

At the center the charged \(e_1,e_2\) temporal modes are periodic (AP cancels their seam sign), while the \(e_3\) temporal modes are AP. Let \(R\) project to the eight charged constant Dirac modes. They lie in genuine \(P_0\), so \(H_0 R=a\Gamma R\), \(a=m+\tau\). Rotation about \(e_1\) leaves that color pointwise fixed including its seam, so its original four constant contacted singulars stay *exactly* \(a\). In contrast, the first perturbation from charged \(e_2\) reaches only neutral \(p_0=\pm\omega,\ p_1\in (2\pi/b)\mathbb Z,\ p_2=\pm q,\ p_3=0\). The spatial Fourier alias comes from the true intercell indicator. Every such mode has native \(P_0=0\) because its full direction-2 cell sum is zero. The space \(\mathscr L\) spanned by these actual fine modes and all their spin components reduces the base Hamiltonian for every \(\tau\): \(D_{m,0}\) is diagonal there and its literal terminal vanishes. This is not the generally incorrect assumption that the neutral coarse block is zero.

For the exact \(p_1=0,\ p_2=q,\ p_0=\omega\) tile, the genuine Wilson first derivative \(Y_{p0}\) is a nonzero real multiple of \(b^{-1}\gamma_1\) times the fixed \(e_2\to e_3\) rotation. Indeed the two directional shift derivatives are \(a(x)L_1\) and \(-a(x-\hat1)L_1\); at \(p_1=0\) the scalar terms cancel, and the two spin terms add. The temporal cosine coefficient is \(1/2\) except at the self-paired AP momentum \(\pi\), where it is one; the \(p_2=q\) coefficient is \(1/2\). With \(\Sigma_p=|X_0(p)|\) and \(V_p=X_0(p)/\Sigma_p\), the genuine polar Sylvester derivative is
\[
 D_1(p,0)=\frac{Y_{p0}-V_pY_{0p}^\dagger V_0}{2(\Sigma_p+1)}
          =\frac{(I-V_p)Y_{p0}}{2(\Sigma_p+1)}.
\]
The second equality uses \(V_0=-I\), \(Y_{0p}^\dagger=\Gamma Y_{p0}\Gamma=-Y_{p0}\); all color signs are included in this gamma-Hermitian identity. Since \(|\sin q|\ge\sqrt3/2\), \(I-V_p\) has singular values bounded below uniformly (free Wilson symbols are uniformly bounded). After factoring the common Fourier phase and factor \(1/b\) of the intercell indicator, this tile depends uniformly smoothly on \(p_1\) near zero (the literal free polar formula has a uniform donor gap). Thus the same lower bound \(c/b\) holds on every alias in a fixed sufficiently small \(|p_1|\) interval; there are at least \(c' b\) such aliases. They are orthogonal, so \(D_1\) sends each normalized \(e_2\) constant spinor into \(\mathscr L\) with squared norm at least \(c/b\). In particular \(RD_1R=0\). Every alias reached here stays far from the physical zero: with \(p_0\) near \(\pi\), Wilson scalar \(W_p=\sum_\mu(1-\cos p_\mu)-1>0\) for \(n\ge6\), so \(\sigma(D_0(p))\ge1/\sqrt2\). The same physical positive-mass inequality holds for \(D_{m,0}(p)\).

## Strict quadratic coefficient with full genuine contact

Use the sign \(\sigma=\pm1\) and a unit charged \(e_2\) eigenvector \(u\) of \(\Gamma\) with that sign. Define the genuine \(H_j\) Taylor coefficients using the fixed \(\eta\)-expansion with \(H_1=(1-m)\Gamma D_1\), \(H_2=(1-m)\Gamma D_2\). All actual terminal derivatives are identically zero on this chart by intercell geometry. First compare the same coefficient while varying an auxiliary \(s\in[0,\tau]\) in the *existing* true contact, without changing any matrix element of that contact. Since \(H_1 u\in\mathscr L\), its second-order effective **singular** coefficient is the quadratic form
\[
 B_\sigma(s)[u]=\sigma\langle u,H_2u\rangle+
 \left\langle H_1u,(m+s-\sigma H_{0,\mathscr L})^{-1}H_1u\right\rangle,
 \qquad H_{0,\mathscr L}=(\Gamma D_{m,0})|_{\mathscr L}.
\]
For the physical value \(s=\tau\) this is standard Hermitian reduction on the original AP operator; the same exact algebra on \(\mathscr L\) defines a smooth interpolation. If \(\pm(m+\tau)\) is isolated from the other base modes of the exact spatial coarse zero sector, this is the compression onto the charged \(e_2\) chiral pair. If there is an accidental base coincidence, it is still the diagonal form on \(u\) after reduction of the entire degenerate eigenspace: \(H_1u\) is entirely in the uniformly hard \(\mathscr L\), so \(u\) lies in the first-order kernel. To see this latter assertion at order two, perform standard finite-dimensional degenerate perturbation first in the complete \(\sigma a\) eigenspace: the second effective matrix on the zero eigenspace of its first perturbation is the compression of \(H_2+H_1(\sigma a-H_0)^{-1}_{\rm out}H_1\). Its form on \(u\) has exactly the same formula. This also follows by expanding the fixed spectral projector holomorphically in \(\eta\) before diagonalizing its first effective matrix.

At \(s=0\), \(B_\sigma(0)=0\). For \(m>0\) this follows directly from the bare normal half-GW identity \(|D_m|^2=m^2+(1-m^2)|D|^2\). The bare zero modes have no linear shift because \(RD_1R=0\) and the true finite-cutoff bare complement is invertible, so their bare singulars are \(O_{n,b}(\eta^2)\) before the mass deformation (e.g. exact soft Schur with bounded triangular factors). Therefore their massive singulars are \(m+O_{n,b,m}(\eta^4)\), and the indicated second-order coefficient is zero. Its expression is continuous also at \(m=0\) since the only returning space is uniformly hard and no intra-soft first derivative appears. This extends the claimed intercept to \(m=0\), without identifying a signed branch at the exactly massless untuned zero.

Now \(H_{0,\mathscr L}\) does not change with \(s\). For \(m+\tau<1/\sqrt2\), differentiation gives the strictly negative form
\[
 \frac{d}{ds}B_\sigma(s)[u]
  =-\|(m+s-\sigma H_{0,\mathscr L})^{-1}H_1u\|^2
  \le -c(1-m)^2 b^{-1}.
\]
The quantitative lower magnitude uses the actual first-return tile together with the uniform upper norm of the resolvent denominator, not a false upper or lower bound on the full soft inverse. Thus at the prescribed positive microscopic \(m=O(n^{-2})\) and true \(\tau\asymp b^{-1}\), eventually
\[
                  B_\sigma(\tau)[u]\le -c\tau b^{-1}<0.
\]
Even in the accidental-degeneracy case this negative Rayleigh value in the actual first-order kernel forces a negative quadratic singular correction there by variational min-max. The unaffected \(e_1\) exact singulars remain at \(a\), so the original \(e_1/e_2\) low family is not a single common quadratic correction. All statements pertain to the original \(\tau\) at the endpoint; the scalar interpolation is only a monotonicity identity for its coefficient.

Finally this actual profile and \(P_0\) still have the spectator \(x_3\) reflection, with \(i\gamma_0\gamma_1\gamma_2\) restoring the spin shift and anticommuting with \(\Gamma\). Together with microscopic Kramers symmetry this ensures nonzero singulars have at least fourfold multiplicity on this chart. Accordingly the result is a true distinct **quartet** correction, not a single Kramers doublet. It supplies neither an ambient source/curvature bound nor spectral tuning, and no physical score.

Replay: 13,466 exact modular/BigInt checks of native intercell support, AP aliases, a fully computed polar tile, and pole-free hard resolvent monotonicity. The continuum-volume cutoff and actual coefficient inequality come from the analytic proof, not from treating the modular matrices as physical fields.
