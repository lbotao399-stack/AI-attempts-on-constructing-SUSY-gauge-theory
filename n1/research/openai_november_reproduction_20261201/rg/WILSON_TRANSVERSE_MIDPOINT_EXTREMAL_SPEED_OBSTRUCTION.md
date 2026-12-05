# A transverse physical momentum does not see the longitudinal speed on the actual nonflat extremal cap

This is a diagnostic for the genuinely noncommuting native Wilson–Majorana near-pole reference, not an ambient or continuum statement. At the original isotropic action (\(v=1\)), \(\beta_*=4\log N\), and \(m=-(1-\cos\theta)=-b/\beta_*\), compare two equal-length fixed physical momentum shifts of the **same** original polarized clover-current row. The transverse and previously used longitudinal speeds are not the same even at the original isotropic Wilson action, so neither can be assumed to calibrate a universal physical wave on this chosen background.

Use even \(3\mid N\), original \(U_1=\exp(\theta T_1), U_2=\exp(\theta T_2), U_3=\exp(\phi T_3), U_4=I\), \(\phi=2\pi/N\). The actual gauge-invariant original row \(\ell^\dagger(S_1-iS_2)\) on its frozen clover stencils, its amplitude division and left/right temporal AP conventions are exactly as in the earlier thermal-cap theorem. Its spin-color row lies in the extremal projection \(P\) below (and specifically in the charge-plus branch with direction-three phase cancellation).

## Full spin-color algebra and transverse Schur estimate

Use Hermitian adjoint spin-one generators \(J_i\), \([J_i,J_j]=i\varepsilon_{ijk}J_k\), and the actual Euclidean gamma matrices. Put \(a=1-\cos\theta\) and \(R=i\gamma_1\gamma_2\). At \(p_1=p_2=0\), the spatial Wilson \(12\) term plus bare mass is \(a(1-J_3^2)\). The two axis kinetic part is \(i\sin\theta\,K_0\), where \(K_0=\gamma_1J_1+\gamma_2J_2\). The exact square is
\[
 K_0^2=2I-J_3^2+R J_3 .
\]
Thus \(P=\mathbf1_{\{K_0=0\}}\) is the pair of extremal charge/spin subspaces \(J_3=\pm1,\ R=\mp1\). On \(Q=1-P\), \(K_0^2=2Q\) exactly. Both \(P\) and \(Q\) reduce the full static AP pencil at original \(p_3=\phi\): the possibly nontrivial \(3\)-direction kinetic uses \(\gamma_3\sin(\phi+\phi J_3)\) with the conventionally equivalent sign of \(J_3\), and is diagonal in color and preserves \(R\); \(\gamma_4\) likewise commutes with \(R\). The small \(\phi=O(1/N)\) term on \(Q\) is kept.

Change instead \(p_1\) to \(p=q/N\) with fixed \(q\), leaving \(p_2=0,p_3=\phi\). The exact perturbation of spatial Wilson and kinetic in direction one is
\[
\begin{split}
 \Delta W_1&=(1-\cos p)(I-a J_1^2)+\sin p\,\sin\theta J_1,\\
 \Delta K_1&=i\gamma_1\{\sin p\,(I-aJ_1^2)+(\cos p-1)\sin\theta J_1\}.
\end{split}
\]
All linear pieces in the \(P\)-\(P\) block vanish except the suppressed \(a\sin p\) term:
\(P J_1P=P\gamma_1 J_1P=0\) because \(J_1\) sends an extremal color to \(J_3=0\), and \(P\gamma_1P=0\) because \(\gamma_1\) flips \(R\) while preserving color. Consequently
\[
\|P\Delta D P\|\le C(a/N+N^{-2}),\quad
\|P\Delta D Q\|+\|Q\Delta D P\|\le C/N .
\]

A uniform complementary AP inverse estimate must be made before discarding soft modes. For real lattice momenta \(-\pi\le t<\pi\), at \(|t|\le t_0\) small fixed the imaginary Hermitian part on \(Q\) when \(p=0\) is \(\gamma_4\sin t+\sin\theta K_0+O(1/N)\), with the \(3\)-direction term included. The time term anticommutes with every spatial kinetic term and \(K_0^2=2Q\). Its singular lower bound is \(c(|t|+\theta)\) for all sufficiently large \(N\): the \(3\) shift is \(O(1/N)\ll\theta\), and the real part has norm \(O(t^2+\theta^2)\), small relative to \(c(|t|+\theta)\) after fixing \(t_0\). At \(|t|\ge t_0\) the real part has positive margin \(1-\cos t-O(\theta^2)>c\). Changing \(p\) shifts the full complementary block by \(O(1/N)\), harmless uniformly, hence
\[
 \|(Q D(p,t)Q)^{-1}\|\le C/(\theta+|t|).
\]
The actual effective projected pencil differs from the unperturbed \(P D(0,t)P\) by its direct projected perturbation and the exact \(P\)-\(Q\) Schur correction; its norm difference is
\[
 C(a/N+1/(N^2\theta)).
\]
The exact \(P D(0,t)P\) bands have uniformly bounded inverse norm \(\le C/|t|\) at AP frequencies (time imaginary part and the spatial \(3\) term anticommute, and away from zero use the positive temporal Wilson real part). Since every AP \(|t|\ge\pi/N\), the resolvent perturbation is relatively \(O(a+1/(N\theta))=o(1)\). The difference of the full \(P\)-\(P\) inverse blocks on every AP mode is therefore bounded by \(C(a/N+1/(N^2\theta)) |t|^{-2}\). Summing the **original AP** Fourier series, not a replacement propagator,
\[
 \left\|\frac1N\sum_{t\ \mathrm{AP}}e^{itr}
 \big[P D(p,t)^{-1}P-P D(0,t)^{-1}P\big]\right\|
 \le C(a+1/(N\theta))
\]
at every time separation \(r\), from the finite AP sum \(\sum_t|t|^{-2}\le C N^2\). This bound already includes any coupling of the two opposite-charge slow sectors; no assumption that the selected charge remains an invariant subspace after the transverse shift is made.

## Actual same-cap implication

At the original \(r=N/2\) and matched central mass, the unshifted divided current reads \(1/2\) statically. Hence the same polarized original row with \(p_1=q/N\) rather than with only \(p_3=\phi\) gives
\[
 F^{\mathrm{trans}}_{N/2}=1/2+O(\beta_*^{-1}+\sqrt{\beta_*}/N).
\]
For \(p_1=0,\ p_3=\phi+q/N\), its exact same-mode longitudinal formula is
\(F^{\mathrm{long}}_{N/2}\to1/[2\cosh(q/2)]\) for fixed \(q\ne0\). These marked functions are gauge-invariant physical Fourier smearings of the same underlying local original current in the specified cap, not observables of the fixed gauge field alone. The actual earlier conditioned full-propagator thermal slab Schur estimate is uniform in the fixed unit endpoint waves, so after true full Pfaffian/Wilson weighting and normalizing the same cap, both divided rows stay within \(O(k/\sqrt{\beta_*})\) of these respective static values. There is no matching of the two responses by a normalization (the common normalization cancels). Thus there is a concrete anisotropy at the level of this **conditioned extremal-current diagnostic** even at exactly the original isotropic action. It warns against calling its one successful longitudinal fit an isotropic wave calibration. This is not a test of full rotational invariance of the ambient tensor hierarchy: the exterior, selected branch, current component and polarization were all fixed and single-component directional matrix elements need not alone test tensor covariance. No claim is made about rotating and integrating the exterior or about missing ambient C07/X2/X3 gates.

## Quantified crossover at transverse momentum of order \(1/(aN)\)

A nonvanishing transverse response need not be absent at every scale; it occurs outside the bounded physical Fourier-momentum family. Let \(a=1-\cos\theta=b/\beta_*\), pick the integer \(n_N\) nearest \(q/(2\pi a)\), and use the actual lattice Fourier label \(p_1=2\pi n_N/N\), at the same \(p_2=0,p_3=\phi\), \(\phi=2\pi/N\). Then \(aNp_1=q+O(a)\), but the physical transverse Fourier label is now \(O(\beta_*)\), not cutoff independent. Put \(J=J_3|_P\) and \(\Gamma=2 P\gamma_1J_1^2P\) on the true extremal space. The spin-one matrix element between \(J_3=\pm1\) in \(J_1^2\) is \(1/2\), and the diagonal piece is killed by \(\gamma_1\)'s transverse-spin flip on \(P\). Thus \(\Gamma\) is a Hermitian involution, anticommutes with \(J,\gamma_3,\gamma_4\), while \(J\) commutes with \(\gamma_3,\gamma_4\).

Set \(\kappa=2\pi,\ x=q/2\) and choose the convention in which the formerly matched charge is \(J=-1\). The entire projected spatial kinetic after multiplication by \(N\) tends to the Hermitian
\[
 H=\kappa\gamma_3(I+J)-x\Gamma .
\]
This includes the now coupled formerly matched and mismatched charges. The same full AP complementary inverse Schur proof works since \(p_1=O(\beta_*/N)\ll\theta\). The error from the spatial real terms, the formerly bare shift \(p_3\) trigonometry, and the exact Schur complement is \(O(\beta_*^{5/2}/N^2+a/N)\) in each AP projected pencil compared with \(1-\cos t+i\gamma_4\sin t+iH/N\). Here direct Wilson costs \(O(p_1^2)\), the \(P\)-\(Q\) Schur costs \(O(p_1^2/\theta)\), and \(a\sin p_1=q/N+O(a/N)\). Multiply by the original \(\mathrm{AP}\) sum bound \(C N\) after the second resolvent identity to obtain a uniform physical-time selected error \(O(\beta_*^{5/2}/N+a)\). The ideal pencil has the harmless same real temporal Wilson margin and anticommuting spatial/temporal imaginary terms.

To diagonalize the squared spatial spectrum, let \(C=\gamma_3J\), \(Y=\kappa\gamma_3-x\Gamma\) and \(z=\sqrt{\kappa^2+x^2}\). Then \([C,Y]=0,\ C^2=1,\ Y^2=z^2\), and \(H=\kappa C+Y\). Its squared energy projectors are \(\Pi_\pm=(1\pm CY/z)/2\), with energies \(z\pm\kappa\). In the originally selected charge \(J=-1\), \(\langle CY\rangle=-\kappa\), since the \(\Gamma\) term flips charge, and therefore the weights are \(\langle\Pi_\pm\rangle=(1\mp\kappa/z)/2\). The same AP midpoint formula with \(B=1\), \(c=(z\pm\kappa)/N\) applies to each squared energy (they commute with \(\gamma_4\)). It yields the genuine same-source transverse crossover limit
\[
 \frac{1+\kappa/z}{4\cosh[(z-\kappa)/2]}
 +\frac{1-\kappa/z}{4\cosh[(z+\kappa)/2]} .
\]
In particular the light spectral energy is quadratic \(z-\kappa=x^2/(2\kappa)+O(x^4)\) near \(q=0\), not a fitted constant transverse relativistic speed. On the genuine coupled thermal cap the existing fixed-endpoint AP bound incurs only \(O(k/\sqrt{\beta_*})\), unchanged by this assignment of spatial labels. This crossover provides a normalization-free cutoff-scale test of the conditioned band. Using its \(O(\beta_*)\) physical momentum to assert a fixed physical isotropic kinetic response would conflate two cutoffs. No ambient statement.

For a **fixed** transverse physical label \(p_1=Q/N\), one can further sharpen the static bound by retaining the off-diagonal patch instead of bounding its linear effect. Use the same \(H\) with \(x=aQ/2\) shrinking to zero; no integer cutoff rounding is needed when \(Q\) is a fixed torus momentum. The AP comparison error to this ideal pencil is \(O(\sqrt{\beta_*}/N)\): the leading kinetic term is kept, the curvature-dependent \(P\)-\(Q\) Schur costs \(O(1/(N^2\theta))\), and the exact \(3\)-direction trigonometric error is \(O(1/N^2)\). Its diagonal midpoint expansion is
\[
F^\mathrm{trans}_{N/2}=
\frac12+\frac{a^2Q^2}{32\kappa^2}(\operatorname{sech}\kappa-1)
+O(a^4+\sqrt{\beta_*}/N).
\]
The \(O(a)\) perturbation only mixes opposite charge and therefore the selected static diagonal responds at order \(a^2\) with the displayed negative coefficient. The low branch itself changes the midpoint only at order \(a^4\); the leading \(a^2\) comes from mixing in the high opposite-charge branch. This is a sharp fixed-field estimate, not a sign claim after coupling arbitrary active thermal slabs, where the currently controlled true-cap error can be larger.

## The directional distinction survives differentiation in the calibrated temporal-speed family

This statement is along the previously justified **relative** temporal action deformation (not isotropic kinetic-only scaling). In canonical variables divide the full operator by \(Z\), use \(m=-a+Zu/N\), let \(v=1/Z\), and keep \(s=0\). Its static pencil is
\[
(1-\cos t)+i\gamma_4\sin t+u/N+v(W_{\mathrm{sp}}-a+K_{\mathrm{sp}}).
\]
Cofinal compact \(v\) near 1 and \(u\) near 0 preserve the same \(Q\) lower bound. The derivatives of \(Q\)-inverse in \(v,u\) are at most \(C/(\theta+|t|)\): the actual differentiated \(Q\) pencil is \(O(\theta)\) for \(v\) and \(1/N\) for \(u\), and the resolvent identity pays two factors \(C/(\theta+|t|)\). Derivatives of the projected transverse Schur perturbation are consequently still bounded by \(C(a/N+1/(N^2\theta))\). The unperturbed \(P\) derivatives of the pencil itself are \(O(1/N)\) because the whole formerly matched spatial \(12\) term annihilates the extremal space and the remaining static \(3\) phase is \(O(1/N)\). The differentiated selected resolvent difference therefore bounds one term by \(C(a/N+1/(N^2\theta))/|t|^2\) and the other two by \(C(a/N+1/(N^2\theta))/(N|t|^3)\). Both normalized AP sums are \(O(a+1/(N\theta))\). This proves \(C^1\) convergence of the fixed-transverse physical row to the unshifted one. At balanced \(u=0\) in the limit this row has **zero** canonical midpoint speed derivative, while the fixed longitudinal shifted row has derivative \(-(\pi/2)\operatorname{sech}(\pi v)\tanh(\pi v)\) at \(|q|=2\pi\). Apply the actual full-slab temporal-action \(C^1\) transport, including complete Pfaffian covariances, to both fixed on-cap rows; the corresponding limiting distinction survives in the same genuine coupled cap. This is a conditional mode-direction assertion, not an ambient tensor or isotropic Ward closure.
