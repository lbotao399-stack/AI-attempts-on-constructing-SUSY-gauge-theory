# An integrated Schur zero at a negative bare mass and flat thermal holonomy

Issue #138, Wilson–Majorana C15, input d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a. Use the physical normalization, source family and orientation in signed_mass_composed_window.md. This theorem uses one actual elementary gauge stage \(L=3\). The Wilson and noise exponents carry the same \(\beta\), with the original admissible patch order \(J\), next ratio \(L'\) and positive penalty \(p\) fixed, and the legal nonwrapping and even-period assumptions of the flat-target estimate below. This family is contained in the original calendars. Set \(V=I\) on spatial links and on all temporal links except the coarse temporal cut \(t=n_t-1\), where \(V_0=h_T=i\sigma_3\). This is a periodic flat SU(2) configuration of noncentral thermal holonomy.

For all sufficiently large \(\beta\), **on each compatible torus there is an actual real mass \(-x_*\) with a kernel vector of the integrated \(D_{\rm out}(V,-x_*)\)**. The true oriented scalar \(Z_V(-x_*)\) is strictly positive. The uniform bracket is
\[
 r_1(\beta)< x_* < x_+(\beta),\qquad
 x_+(\beta)=32 B S(\beta)^2=O_{J,L',p}(\log\beta/\beta),              \tag{4}
\]
where \(r_1\) is the positive real window in the companion theorem with \(L=3,j=1\); the upper scale is defined explicitly below. A zero of the unpinned next quadratic is relevant even on a fixed torus as \(\beta\) varies. The crossing mass can depend on that torus. A next positive pin can lift the zero. The statement leaves its actual range, the infinite-volume measure and the critical trajectory undetermined.

## Fixed target, scalar and exact symmetry subspace

For this elementary stage, set \(Q=Q_U,\ M_U(m)=D_W(m,U)+Q_U^TQ_U\). The inverse is uniformly bounded by \(\gamma^{-1}\) on \(|m|\le\gamma=2/[L^3(L^2-1)]\) by the direct bare variance bound (the actual elementary contact is \(I/3\)). Restrict also to the common physical bare interval \(|m|\le1/2592\). The normalized tagged law \(\nu_{V,m}\) includes the bare Wilson weight, original oriented \(\mathrm{Pf}(C_fM_U(m))/\mathrm{Pf}(C_f)\), factor \(3^{-6N_c}\), and all physical gauge kernels. The accretive homotopy in the companion note makes its scalar positive. At real \(m\) in this interval,
\[
 D_{\rm out}(V,m)=\mathbb E_{\nu_{V,m}}\,L(I-Q_U M_U(m)^{-1}Q_U^T),
 \qquad D_{\rm out}^\dagger=\gamma_5D_{\rm out}\gamma_5 .             \tag{5}
\]
The second equality follows from \(D_W^\dagger=\gamma_5D_W\gamma_5\), spin-trivial real \(Q\) and the real normalized law. The matrix entries depend real-analytically on \(m\): their raw numerator and denominator are mass polynomials and the latter is nonzero.

Let \(E=\operatorname{span}_{\mathbb C}\{e_1,e_2\}\) be the transverse adjoint-color plane and \(\mathcal C\) the space of constant coarse functions valued in \(E\otimes\mathbb C^4\), in the canonical site frame with the AP sign on the same cut as \(h_T\). The fine cut can be placed at the matching cell boundary. We prove this eight-dimensional subspace reduces the **full integrated matrix** and its restriction is Hermitian.

1. The global gauge transformation \(h_T\) fixes \(V\). Its adjoint is \(-I\) on \(E\) and \(+I\) on the axial color. Gauge covariance therefore splits the two color spaces at every mass. Ordinary spatial translations fix \(V\) and the spin seam. In the transverse sector a coarse time translation \(t\mapsto t+1\) also acts as ordinary translation after restoring the target. The pull moves the \(h_T\)-link from \(n_t-1\) to \(n_t-2\). Apply the coarse site gauge \(g_{n_t-1}=h_T\), with \(g_t=I\) elsewhere. It restores the original \(V\) under \(V_{xy}\mapsto g_x V_{xy}g_y^{-1}\). The AP pull contributes \(-1\) exactly on the slice \(n_t-1\), where \(\mathrm{Ad}(g)\) contributes \(-I\) on \(E\). The product is \(+I\) there. Consequently in this color sector \(D_{\rm out}\) commutes with every ordinary coarse translation. The common invariant subspace of these unitaries is \(\mathcal C\); its orthogonal projection commutes with \(D_{\rm out}\).
2. Under origin-centered simultaneous inversion of all four coordinates the reflection spin representative is \(\pm\gamma_5\) (product of the four \(i\gamma_\mu\gamma_5\)). The temporal cut now carries \(h_T^{-1}=-h_T\) at \(t=0\). Multiply the fundamental target by the flat center cochain equal to \(-I\) on these temporal bonds only. The source-free generated adjoint quadratic is invariant under precisely this operation. Indeed the centered fine pullback crosses the same coarse faces, leaves bare plaquettes and all adjoint shifts unchanged, and multiplies each same-tag predictor by the same sign as the target using the cover-frame covariance; the joint noise and tag likelihoods agree. Winding fundamental source insertions retain their own characters under this change of variables. The resulting link is \(h_T\) at \(0\). Apply \(g_0=I,\ g_t=h_T\) for \(t\ne0\) to return the twist to \(n_t-1\). The inversion's AP sign is \((-1)^{\lfloor -t/n_t\rfloor}\); it cancels the adjoint action of this \(g\) on \(E\). The resulting unitary on \(\mathcal C\) acts as \(\pm\gamma_5\), because its site permutation fixes constants. Thus \(D_{\rm out}|_{\mathcal C}\) commutes with \(\gamma_5\).
3. In both steps, the original centered blocking is covariant under translations by a whole fine cell and coordinate inversion; the October channel identities permute and sum the original tag array. Pullback of the physical spin seam and ordinary site gauge covariance are applied to the entire Berezin push. Gates used in individual hard-tag choices need no differentiation. Equation (5) on the reducing subspace now proves \(D_{\rm out}|_{\mathcal C}\) is Hermitian. This converts a sign on test vectors into a genuine Schur singularity via a real eigenvalue crossing.

## A signed test estimate under the physical posterior

In the forest gauge fixing of PR #208 all embedded roots are fixed. At the reference \(U^\#(V)\), in-cell links are \(I\), and positive fine links crossing a cell face carry \(V_b\). For any unit \(v\in\mathcal C\), \(u_0=Q_\#^Tv\) has unit norm and \(Q_\#u_0=v\) because the flat in-cell mean is a coisometry. Across the true thermal fine cut the AP sign and \(\mathrm{Ad}(h_T)|_E=-I\) cancel. Thus each signed fine translation satisfies \(T_{\mu,\#}u_0=u_0\), \(D_W(0,\#)u_0=0\), and \(M_\#(0)u_0=u_0\). Direct evaluation gives \(L m/(1+m)\) on this subspace for the reference alone. We next estimate the integrated matrix under the full law.

Write \(\ell=2(L-1)\), \(\sigma^2=\sup_X\mathbb E_{\nu_{V,-x}}\epsilon_X^2\), where \(\epsilon_X\) is the maximum adjoint link difference between the actual rooted representative and \(U^\#(V)\) on links incident to cell \(X\), including both orientations. The fixed-flat-target entropy theorem, valid for arbitrary commuting holonomy and these signed masses, yields \(\sigma\le S(\beta)\), uniformly in volumes. Here are its explicit constants for \(\beta\ge1\), in the notation of the original patch \(P\):
\[
\begin{split}
 R&=(J+4)L,\quad D=(8R+1)^2,\quad C_F=\max(2,\operatorname{alignCost}(P)),\\
 R_{\rm loc}&=(J+6)L+2,\quad N_P=6(2R_{\rm loc}+3)^4,\\
 A_{LJ}&=(2L^4-1+L)D+32R(C_F+1)D,\quad
 C_{\rm pin}=L+128RD(C_F+1),\\
 K_{\rm pin}&=48+2p C_{\rm pin}^2/L^4,\quad
 \bar E=(2/\beta)[6\log(10/\gamma)+K_{\rm pin}+4\log24+6\log\beta],\\
 S(\beta)&=\min\!\left(2,\ 2\left[A_{LJ}\sqrt{2N_PL^4\bar E}
                                +\sqrt{16L^4\bar E/p}\right]\right).
\end{split}                                                       \tag{6}
\]
In this import the positive lower Haar ball is taken near the actual flat lift, all likelihoods sum to one there, and the action--pin energy under the posterior is bounded by a partition-ratio comparison between \(\beta\) and \(\beta/2\) **at the same mass and patch data**. Translation at a gauge-equivalent constant commuting \(V\) bounds each fine face and pin mismatch. The actual all-tag local path estimate then implies (6). All constants are independent of the fixed mass in the given range. Root-fixed comparison is used inside the estimate; it does not replace the history law.

In this paragraph \(u=M_U(-x)^{-1}Q_U^Tv\) uses the direct elementary normalization in (5). For a random vector \(Y\) write \(\|Y\|_2=(\mathbb E\|Y\|^2)^{1/2}\). Put \(Z_u=\|u-u_0\|_2\). Using the equation for \(M_\#(0)u_0\), obtain
\[
 M_U(-x)(u-u_0)
  =(Q_U^T-Q_\#^T)v-[M_U(-x)-M_\#(-x)]u_0+xu_0 .
\]
For deterministic tests, path telescoping bounds the RMS differences of \(Q,Q^T\) by \(\ell\sigma\). The \(M\)-difference has RMS at most \((8+2\ell)\sigma\) on any deterministic unit vector, by the eight Wilson hops and the split \(Q_U^T\Delta Q+\Delta Q^TQ_\#\). Consequently
\[
 Z_u\le\gamma^{-1}[(8+3\ell)\sigma+x]\le K(\sigma+x),
 \qquad K=(9+3\ell)/\gamma.
\]
Use \(\|Q_U\|\le1\) and the flat mode to get \(\|v-Q_Uu\|_2\le\ell\sigma+Z_u\). The four-component direct-sum of \(T_{\mu,U}-1\) on \(u_0\) has RMS \(\le2\sigma\); its norm on the error is at most \(4Z_u\), because each unitary difference has norm at most two. Finally \(\|u\|_2\ge1-Z_u\). These bounds apply with the full fixed-target law at the actual mass.

The exact identity at \(m=-x\) is
\[
 L^{-1}\operatorname{Re}\langle v,D_{\rm out}v\rangle=
    \mathbb E_{\nu_{V,-x}}\big[\|v-Q_Uu\|^2+E_U(u)/2-x\|u\|^2\big].
\]
Set \(B=(\ell+K)^2+(2+4K)^2/2\). If \(0<x\le1/(32B)\) and \(32B S(\beta)^2\le x\), then \(S,x\le1/(32B)\) and \(Z_u\le K/(16B)\le1/2\). The two positive terms together are bounded above by \(B(\sigma+x)^2\); the last term is at most \(-x/4\). Thus for each unit \(v\in\mathcal C\)
\[
 L^{-1}\operatorname{Re}\langle v,D_{\rm out}(V,-x)v\rangle
 \le 2B S(\beta)^2+2Bx^2-x/4\le-x/8.                             \tag{7}
\]

Choose \(\beta\) large enough that \(x_+(\beta)=32B S(\beta)^2\le\min(1/2592,\gamma,1/(32B))\). Such \(\beta\) exist since (6) tends to zero. At \(-x_+\) the Hermitian restriction is strictly negative; on \([-r_1,0]\) it is strictly positive by (1). For each fixed torus the smallest eigenvalue of the restriction is continuous in mass. The intermediate value theorem gives (4) with an eigenvector in \(\mathcal C\). This vector is annihilated by the full integrated operator by invariance. The lower bound on the first pinned fine matrix holds throughout, so the actual source-free scalar remains strictly positive, including at the crossing. Both endpoints were derived with period-independent constants. In particular every fixed \(\beta\)-independent open mass interval about 0 fails for the unpinned generated inverse when all large \(\beta\) and real targets are allowed. This does not evaluate the mass-tuning equation on a physical continuum trajectory.

## Immutable source and independent checks

- Repository lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory at e4839f6c9cc57e21d0992fafc54f5c765ddc9d18, n1/research/cliff40_20261126/09/actual_local_rms_bridge.md lines 9–53,132–141,177–216, especially (1)–(3) and the final fixed-flat formulas. Same pin, coarse_lift_reference.md lines 13–33, and all_v_orbit_quadratic_gap.md lines 60–78. The earlier upper bound there concerns a massless test at \(V=I\). Its signed_flat_history_singularity.md concerns a fixed two-stage history. The integrated kernel zero here uses the distinct thermal holonomy, the actual signed fixed-target law, and the symmetry of \(\mathcal C\).
- At d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a, n1/research/cliff40_20261126/02/thermal_centered_obstruction.md lines 319–348,364–386 for signed translations and reflections of the entire kernel; n1/research/october_recovery_20261125/15_majorana_block.md lines 25–43,57–83, for charge, Wilson shifts and centered paths. The same head, this packet's actual_flat_center_lift_selection.md lines 20–55,57–67 proves invariance of the neutral generated coefficient under the noncontractible center sheet used in step 2. The common signed bare interval is recorded in n1/research/october_recovery_20261125/13_wilson_interface.md lines 90–107.
- Original charged-source and gauge kernels, W1 R.0/S.9, W5 and November donor pins are listed in signed_mass_composed_window.md. For spatial/temporal pullbacks specifically, yang-mills-group/OpenAI-YM-20261028 at 3456e5e75cf8d4cd558955a5c7638fba2d68f464, YM/Branch/Covariant.lean lines 13–54,56–67; YM/Wilson/Law.lean lines 29–32,45–59.
- The companion Lean file checks the ordered-field budgets, exponent identities restoring the thermal seam, and the symmetry implication \(D^\dagger=JDJ,\ JD=DJ,\ J^2=I\Rightarrow D^\dagger=D\). The exact Python checks exercise the center sheet, thermal sign and embedded frame identities. The passage to the actual law and the eigenvalue crossing are hand proofs.

