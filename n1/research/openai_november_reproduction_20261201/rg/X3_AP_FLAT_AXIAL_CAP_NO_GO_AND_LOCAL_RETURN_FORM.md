# Native AP one-slice flat-axial capture obstruction and local return form

Wilson–Majorana X3 only. Original physical transfer \(T=A^{1/2}KA^{1/2}\), \(A=vF\), full physical Gauss Hilbert space and both AP arcs. Use the normalized central one-link temporal Wilson convolutions in \(K\), unit constant eigenvalue; multiplying the whole transfer by a scalar cancels in every quoted AP ratio. Work at \(\beta=4\log N\) and along any real compact near-pole family \(m=-b_N/\beta\) with \(b_N\) bounded and in the proved original hopping domain for large \(N\). The estimates below do not require strict-subpole positivity of individual Pfaffians, prescribe no new \(m_N\), and do not identify a restricted mass with the tuned one. Native inputs: the canonical coherent \(F=e^R\det(b)\Gamma(b^{-1})e^{R^\dagger}\) and transfer normalization in original source transfer; same \(A,F\) conventions and fixed-compact-hopping \(e^{\pm C V_s}\) bounds in WARD_PADDED_CURRENT_AREA_OVERLAP_AND_RAW_PRESSURE.md / WARD_FORWARD_PW_TRIAL_AREA_NORM.md. For bounded \(b_N\) the hopping stays in a compact set away from \(1/6\); the positive one-body spin metric and bounded local pairing coefficients therefore give these constants uniformly. \(V_s=N^3\).

## 1. Gauge-invariant axial cap event supported on one actual slice

Fix one coordinate plane \(xy\) and choose origin y values \(0,2,\dots,2(\lfloor N/2\rfloor-1)\) and all \(x,z\); these are pairwise nonadjacent y lines even at the seam. For each selected positive \(xy\) plaquette, its private link is the positive \(x\)-link at the origin. In this family it occurs only in the selected plaquette and in the plaquette based one y-step backwards, which was not selected. Thus the \(M=N^2\lfloor N/2\rfloor\ge V_s/3\) private links are distinct and no private link of one condition occurs in another. On a single fixed spatial slice let \(G_\rho\) be the event that the adjoint chord \(\|\operatorname{Ad}(U_p)-I\|\le\rho\) at all these selected plaquettes. The other links and all exteriors are arbitrary.

Conditional *reference* Haar at the other spatial links (not an interacting gauge conditional) each selected \(U_p\) is the image of its unique private link by isometric left/right multiplication or inversion. For a unit quaternion the adjoint chord is \(2|\mathbf q|\); the two caps have normalized Haar volume at most \(C\rho^3\) for \(0<\rho\le1\). It follows exactly that \(\mu_{\rm Haar}(G_\rho)\le(C\rho^3)^M\). Gauge transformation does not improve this invariant necessary condition, so a chosen gauge / selected axial chart supported in uniformly near-flat fine geometry is also covered. One may choose any fixed positive-density exclusive selection or take a union of at most \(e^{C_1V_s}\) such selections, with its explicit factor. This is not a no-go for coarse flowed fields with unprojected fine fluctuations.

## 2. Actual one-slice AP probability; no pressure loss of order \(N^4\)

Let \(P_G\) denote multiplication by the invariant event. It is a projection commuting with Gauss but not assumed to commute with \(T\). Write \(\Lambda=\|T\|\), \(Z=\operatorname{Tr}_{\rm phys}T^N\). The true diagonal AP marginal is nonnegative:
\[
 \nu_N(G)=Z^{-1}\operatorname{Tr}_{\rm phys}P_GT^N .
\]
Since \(T^N\preceq\Lambda^{N-1}T\) and \(Z\ge\Lambda^N\) on the compact positive physical transfer, we have the exact useful one-step domination
\[
 \nu_N(G)\le \Lambda^{-1}\operatorname{Tr}_{\rm phys}P_GT .
\tag{1}
\]
No independent histories, pointwise gauge Pfaffian sign, or continuum denominator enters. Positivity of \(P_GTP_G\) allows replacing the physical trace by the ambient trace as an **upper** bound. The \(A\) multipliers commute with \(P_G\) and satisfy \(\|A\|\le e^{C V_s}\). Hence the numerator in (1) is at most
\[
 e^{C V_s}\operatorname{Tr}_{\mathrm{ambient}} P_G K
 =e^{C V_s}\dim\mathcal F\;k_\beta(1)^{3V_s}\mu_{\rm Haar}(G),
 \qquad k_\beta(1)\le C(1+\beta)^{3/2}.
\tag{2}
\]
The diagonal expression holds because the native temporal gauge kernel is the product of the original normalized convolutions and identity on the original Fock space; this is a trace identity, not a replacement of the full path measure. The central normalization bound follows by integrating the Boltzmann factor over a \(c/\sqrt{1+\beta}\) identity cap. \(\dim\mathcal F=2^{6V_s}\) in the native polarization.

For completeness a simple uniform lower denominator suffices, independent of the stronger old heavy-current lower. \(K\) dominates the projection onto the constant gauge mode tensored with the Fock identity, by the positive Wilson character eigenvalues. Take the constant gauge-singlet Fock vacuum \(\Omega\). Then \(T\) on the physical space dominates the rank-one positive operator with vector \(A^{1/2}\Omega\), because \(A^{1/2}\Omega\) is Gauss invariant. Thus \(\Lambda\ge\langle\Omega,A\Omega\rangle\). Restrict that single **spatial Haar integral** to every link within \(c/(1+\beta)^{1/2}\) of identity; every plaquette deficit is then \(O((1+\beta)^{-1})\), so \(v\ge e^{-CV_s}\), and \(F\ge e^{-CV_s}\). The reference cap volume gives \(\Lambda\ge\exp[-C V_s\log(2+\beta)]\). This integration provides a lower form on the original transfer, not an assumption that the full system lives in a chosen cap.

Equations (1)–(2) give the explicit finite-volume estimate
\[
 \nu_N(G_\rho)\le\exp[C V_s\log(2+\beta)](C\rho^3)^M .
\tag{3}
\]
In particular any \(\rho=N^{-\gamma}\), \(\gamma>0\) fixed, yields at most \(e^{-c_\gamma V_s\log N}\) for sufficiently large \(N\); the \(V_s\log\log N\) factor is smaller. The same \(\operatorname{Tr} P_GT\) controls the overlap of the selected chart with any fixed \(O(N^{-1})\) upper-transfer window: \(R_b=\mathbf1_{[\Lambda e^{-b/N},\,\Lambda]}(T)\) gives \(\|P_G R_b\|_2^2\le e^{b/N}\operatorname{Tr}_{\rm phys}(P_GT)/\Lambda\). This statement is about selected geometry, not a spectral-gap theorem.

## 3. Both arcs at macro separation and the no-go for microscopic flat retention

Let \(u=(N-t)/2,\ v=t/2\) and \(V_O=T^u O T^v/\sqrt Z\) be the genuine separated AP amplitude of a bounded physical odd mark \(O\) with original source order and complete canonical contacts. This section allows different gauge-invariant endpoint events \(G,H\); it does not require the events or histories to be independent. Schatten Hölder with \(p=N/u,q=N/v\) and scalar compression Jensen gives
\[
 \|P_G V_O P_H\|_2^2
 \le\|O\|^2 \nu_N(G)^{2u/N}\nu_N(H)^{2v/N}.
\tag{4}
\]
To see the exact Jensen input, for a unit eigenvector \(w\) of the positive compression \(P_G T^{2u}P_G\) on its range, \(\langle w,T^{2u}w\rangle^{p/2}\le\langle w,T^{up}w\rangle\), because \(p/2\ge1\). Summing an orthonormal compression eigenbasis proves \(\|P_G T^u\|_p^p\le\operatorname{Tr}(P_G T^N)\); likewise for the other arc (use adjoints). Thus it suffices for **one** cap at a separated clock with \(t/N\) bounded away from 0 and 1 to suppress the normalized two-arc witness beyond every fixed polynomial. For any source-preserving cut \(J\) with range inside \(P_G\), the coarse exact amplitude \(J^\dagger V_OJ\) is dominated by (4). This rules out getting a nonzero polynomial-renormalized X3 witness from such a flat fine endpoint cut. It does not say the unrestricted \(C_O(t)\) is small near the tuned mass.

A different, even stronger obstruction applies to imposing that cut at every microscopic time before iterating. For any input spatial field, each private output variable in the reference kinetic product has normalized density bounded by \(C(1+\beta)^{3/2}\); condition the remaining output variables. Hence \(\sup_U\int_{G_\rho}K(U,V)dV\le [C(1+\beta)^{3/2}\rho^3]^M\); symmetry gives the same column Schur bound. Multiplication by \(A^{1/2}\) and extension to the Gauss subspace then give
\[
 \|B_1\|/\Lambda=\|J^\dagger T J\|/\Lambda
 \le \exp[C V_s\log(2+\beta)] [C(1+\beta)^{3/2}\rho^3]^M.
\tag{5}
\]
Again the product is the *native single kinetic step* only. Thus for \(\rho=N^{-\gamma}\) this ratio is \(e^{-c_\gamma V_s\log N}\). If one uses \(B_1\) repeatedly for an original clock and \(\|O_c\|\) is polynomial, the two-arc quantity \(\|B_1^u O_c B_1^v\|_2/\sqrt Z\) for positive integer \(u,v\), \(u+v=N/2\), is at most \(\|O_c\|e^{-c_\gamma N V_s\log N}\): keep one \(B_1\) in Hilbert–Schmidt norm \(\|B_1\|_2\le(\Lambda\operatorname{Tr}T)^{1/2}\), and use \(Z\ge\Lambda^N\) and the trace diagonal bound above. This is stronger than any needed area-volume comparison of scale \(e^{-C N V_s}\), when such a genuine original comparison has independently been supplied for the chosen mark.

## 4. A directly local one-step sufficient form for admissible (not too thin) cuts

For an arbitrary cut isometry \(J\) with complement \(Q_*=I-JJ^\dagger\), set \(\widehat T=T/\Lambda\), \(B_w=J^\dagger T^wJ\) and \(E_w=B_{2w}-B_w^2\). For any \(w\ge1\), with no logarithm-domain assumption, scalar functional calculus gives
\[
 \Lambda^{-2w}E_w=(Q_*\widehat T^{\,w}J)^\dagger Q_*\widehat T^{\,w}J
 \ \preceq\ w\,J^\dagger(1-\widehat T)J.
\tag{6}
\]
Indeed \(Q_*J=0\) and \((1-s^w)^2\le1-s^w\le w(1-s)\) for \(0\le s\le1\). Unlike an estimate requiring the whole unbounded physical generator, this handles arbitrary cut vectors. Use either (6) or \(\preceq I\), whichever is smaller in the tested scalar term. The positive thermal edge form on one common history splits exactly as
\[
 \langle f,(\Lambda-T)f\rangle
 =\langle f,(\Lambda-A)f\rangle
  +\langle A^{1/2}f,(I-K)A^{1/2}f\rangle .
\tag{7}
\]
Do not assume the first term is individually positive: its required one-sided upper uses the same actual \(A\) and same native \(\Lambda\), with no new bare-reference radius.

For smooth tests, let \(X_{e,a}\) be the original spatial Haar generators, with unit-scale metric, including the actual chart frame. Since \(K\) is the exact product positive contraction, \(1-K\preceq\sum_e(1-K_e)\). For each one-link Dirichlet term,
\(\langle h,(1-K_e)h\rangle=\frac12\int k_\beta(g)\|R_{e,g}h-h\|^2 dg\). Integrating the derivative on the shortest group arc, using Haar invariance, bounds the difference squared by \(d(g,1)^2\sum_a\|X_{e,a}h\|^2\). The true central Wilson tilt has \(E d(g,1)^2\le C/(1+\beta)\): the cap lower for its normalization and the pointwise quadratic deficit bound on the compact sphere yield the directed Gaussian integral. Therefore
\[
 \langle h,(I-K)h\rangle\le \frac C{1+\beta}\sum_{e,a}\|X_{e,a}h\|^2 .
\tag{8}
\]
This uses no independent gauge histories; the product is the prescribed original one-step convolution at fixed spatial Fock fibers.

For a finite-rank positive test weight \(\rho\) and \(f_j=J\rho^{1/2}e_j\), combine (6)–(8): if these endpoint states are in the Haar derivative domains after multiplication by \(A^{1/2}\), then
\[
 \operatorname{Tr}(\rho E_w)\le
  \Lambda^{2w}\min\!\left\{\operatorname{Tr}\rho,\
  \frac{w}{\Lambda}\left[
     \big(\textstyle\sum_j\langle f_j,(\Lambda-A)f_j\rangle\big)_+
       +\frac C{1+\beta}\textstyle\sum_{j,e,a}\|X_{e,a}(A^{1/2}f_j)\|^2
  \right]\right\}.
\tag{9}
\]
This is an explicit **one-time link-derivative** sufficient condition for both source-tested original macro return Grams: use \(\rho=|Y^\dagger|\) on \(u\) and \(|Y|\) on \(v\) in the separately archived lifted-mark criterion. The source-tested normalization remains \(\sqrt Z\,\mathfrak J_N\); \(\Lambda^{u+v}\le\sqrt Z\) removes the common transfer scaling, not the propagated-current denominator. The derivatives must act on the actual \(A^{1/2}=v^{1/2}F^{1/2}\) and the original Gauss-covariant lift. In particular
\[
 X(A^{1/2}f)=\tfrac12(X\log v) A^{1/2}f
       +v^{1/2}(X F^{1/2})f+A^{1/2}X f ,
\]
retaining the Majorana half-frame. If a tested edge only sees its incident plaquettes of adjoint radius \(\rho\) about the identity *fundamental* branch (or either center), (8)'s scalar logarithmic derivative is bounded by \(C\beta\rho\) there, since trace derivatives measure the quaternion vector. This does not bound the cutoff derivative or the fermionic derivative. Thus (9) offers a concrete local feasibility check for a fluctuation-relative coarse cut; (3)–(5) rule out solving it by support in a macroscopically tiny fine chart. Not demonstrated: the required small positive edge form on the true tuned history, its physical odd lower margin, or X3 closure.

Standalone verify_X3_AP_flat_axial_cap_no_go.py returned exit 0 with 3,014 exact checks: periodic exclusive private-link combinatorics; finite positive transfer diagonal dominance and unequal-arc AP Hölder; positive return identity, local edge spectral form and scalar bounds; and conditional one-step Schur cap check in a finite positive convolution control. The controls replay structural inequalities, not the actual tuned source margin or the SU(2) Gaussian cap constants (proved analytically above).


## 5. Sharper scope: repeating *any subthermal* cap kills original propagation

One can improve the denominator used in (3) and (5) to \(\Lambda\ge e^{-C V_s}\) uniformly on the stated compact near-pole mass family, by the original forward PW argument rather than by the elementary all-link vacuum cap. Here is the precise dependence, including where the mass enters. Choose the odd integer scale of doubled spin \(n\asymp\sqrt\beta\) (rounding or parity is immaterial) and the even gauge-singlet \(\phi=\prod_{p}[\chi_{n/2}(U_p)/(n+1)]^2\,\Omega\). Use the physical spatial positive metric \(A=vF\). In the triangular spatial tree which kills all nonwrap \(x\) links, then all nonwrap \(y\) links at \(x=0\), then nonwrap \(z\) links at \(x=y=0\), there are \(2V_s+1\) independent reference Haar non-tree links. Restrict them to caps of radius \(c/n\). Nearby plaquettes have normalized character bounded below by a strict constant, \(\beta E_{\mathrm{sp}}\le C V_s\), and the original \(F\ge e^{-CV_s}\). Hence \(\langle\phi,A\phi\rangle\ge e^{-CV_s}n^{-3(2V_s+1)}\) after absorbing fixed cap constants. For the companion upper norm keep only the \(xy,xz\) plaquettes based at \(0\le x\le N-2\). The selected factors are consecutive relative \(y,z\) link transport products along \(x\); integrate backwards, each integration gives \(\int|\chi_{n/2}/(n+1)|^4dU\le C n^{-3}\). This follows from the SU(2) angle density and \(|\chi_{n/2}/(n+1)|\le\min(1,[(n+1)|\sin\theta|]^{-1})\), splitting endpoint caps at \(1/(n+1)\). Thus \(\|\phi\|^2\le (Cn^{-3})^{2V_s-2N^2}\), and \(\|\phi\|^2/\langle\phi,A\phi\rangle\le e^{C V_s}\) at logarithmic \(\beta\). This is a spatial norm comparison only; the sole mass-sensitive ingredient is the same original uniform \(F\) lower on the stated compact hopping band.

The support in doubled spin on each link is at most \(8n\), by products of representations and incidence. The exact one-link Wilson eigenvalues satisfy \(\lambda_k=I_{k+1}(\beta)/I_1(\beta)\ge e^{-C k(k+1)/\beta}\) in that range. For example multiply the original Bessel ratio bound \(I_{j+1}/I_j\ge(1+2(j+1)/\beta)^{-1}\). Therefore \(\|K^{-1/2}\phi\|^2\le e^{CV_s}\|\phi\|^2\). By the polar form identity for the actual \(A^{1/2}K^{1/2}\), \(\|T^{-1/2}A^{1/2}\phi\|=\|K^{-1/2}\phi\|\); the polar is unitary on the physical space since both terms are injective with dense range at fixed cutoff. On the normalized physical vector \(A^{1/2}\phi/\|A^{1/2}\phi\|\) the inverse form is \(\le e^{CV_s}\), proving \(\Lambda\ge e^{-CV_s}\). No continuum transfer or test-space closure is being used.

In (5) this sharper lower makes the prefactor \(e^{CV_s}\), not \(e^{CV_s\log\beta}\). Consequently any \(\rho=o((1+\beta)^{-1/2})\) with \(M\ge cV_s\) leads to
\[
 \|B_1\|/\Lambda\le \exp[-c' V_s\log(1/(\rho\sqrt{1+\beta}))],
\]
and repeating this microscopic cut removes the macro norm at the corresponding \(N V_s\) exponent. For the true endpoint marginal (3), the trace diagonal still carries \(k_\beta(1)^{3V_s}\); using \(M\sim V_s/2\) makes any cap \(\rho=(1+\beta)^{-p}\) with \(p>3\) sufficient to suppress the actual one-slice native endpoint probability by \(e^{-c_p V_s\log(1+\beta)}\). These are two different thresholds with two different conclusions. The latter is still far weaker than the unfounded assertion that a cap of thermal width \(O(\beta^{-1/2})\) is rare under the interacting physical law.


## 6. The same endpoint cap obstruction for the original width-two current

The core bound can also keep the actual width-two electric/magnetic current instead of assuming it is a bounded one-slice odd operator. Use the exact pinned native factorization \(J_\chi=T\mathcal L_\chi T\) in WARD_PADDED_CURRENT_AREA_OVERLAP_AND_RAW_PRESSURE.md with all force, chronological leaves and source derivatives retained. On each fixed spatial slice, \(\mathcal L_\chi\) is first-order Haar differential with zeroth/first-order coefficients bounded by \(e^{C V_s}\) uniformly on the same compact hopping band: this uses the coherent \(F^{\pm1/2}\) and its fixed-order derivatives, the original canonical contact formulas, and no uncancelled inverse \(v^{-1}\). The known cancellation of the scalar \(X\log v\) inside this *normalized insertion* does not modify the physical transfer \(T\). Its norm control at the half step is legitimate: differentiating the true kernel \(A^{1/2}KA^{1/2}\) once in both variables shows \(XT X^\dagger\) extends boundedly with norm at most \(e^{C V_s}\), for each original Haar generator \(X\). Indeed finite-order \(A^{1/2}\) derivatives and normalized kinetic kernel derivatives bounded in Schur norm contribute only \(e^{C V_s}\) with fixed powers of \(\beta\); the \(F\) derivatives have the same bound by finite-dimensional Duhamel and positive square-root resolvents. Therefore \(XT^{1/2}\) is bounded (dualize the form of \(XT X^\dagger\)), and \(H_\chi=T^{1/2}\mathcal L_\chi T^{1/2}\) has norm at most \(e^{C V_s}\). This is merely an upper operator norm of the complete insertion on the actual transfer; no graph norm at a singular zero mode is divided out.

For disjoint clock \(t\), use the native width-two amplitudes with \(u=(N-t-2)/2\), \(v=(t-2)/2\), so \(u+v=N/2-2\). Schatten Hölder now uses \(p=N/u,q=N/v\), and \(r=N/2\) for the middle factor. The original \(J_\chi=T^{1/2}H_\chi T^{1/2}\) satisfies
\[
 \|J_\chi\|_{N/2}\le \|H_\chi\|(\operatorname{Tr}T^{N/2})^{2/N}
 \le e^{C V_s} Z^{2/N}
\]
because \((\operatorname{Tr}T^{N/2}/Z)^{2/N}\le \Lambda^{-1}(\operatorname{Tr}T/\Lambda)^{2/N}\), \(\Lambda\ge e^{-C V_s}\), and the exact native diagonal trace upper is \(e^{C V_s\log(2+\beta)}\). Therefore the original padded AP amplitude is bounded by
\[
 \|P_G T^u J_\chi T^v P_H/\sqrt Z\|_2^2
 \le e^{C V_s}\nu_N(G)^{2u/N}\nu_N(H)^{2v/N}.
\tag{10}
\]
The usual extra spatial current normalization only changes a fixed polynomial factor. The stricter endpoint cap \(\rho=(1+\beta)^{-p}\), \(p>3\), overcomes even this extensive \(e^{C V_s}\) prefactor at a fixed physical separation. This rules out that cut as a witness for the original complete current as well as the bounded odd blade; it does not rule out unprojected current propagation or compare its absolute smallness with an unknown smaller unrestricted norm. All powers of \(T\) and both event probabilities in (10) use the same gauge, wave, mass and signed AP normalization.

Extended replay passed 3,110 total exact checks, adding 96 finite native-order padded Hölder controls; derivative and fixed-compact-hopping uniform bounds remain analytic inputs, not certified by finite matrix fixtures.

