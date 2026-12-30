# Reducing the nonperturbative curvature-square coefficient to RG and low-weight correlations

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap. Human operator Li Botao. OpenAI Dot independent coefficient lanes, 26 December 2026 UTC. Research only. Follow-up to [exact structure theorem #946](overlap_np_curvature_square_dec26.md), blob **5e5d406f551f0750448c130d11b67620af3e2341**. This note neither evaluates the actual interacting coefficient nor changes the milestone ledger.

Use the selected massless all-axis AP continuum sector and same old low-weight Ward normalization of #946. There \(q_-O=\kappa\,B\), \(B=\partial_+{}^{\dot\alpha}J_{+\dot\alpha+}\ne0\), \(\kappa=4v/u\) for \(\epsilon_{+-}=1\), \(u\ne0\). The aim is to resolve \(\kappa\), not to recalculate the known twisted differential.

## 1. A two-point scalar and an exact finite-cutoff coupling derivative

The mixed two-point identity of #946(4) fixes \(v\) by \(\langle KJ\rangle\) and the curl of \(\langle RR\rangle\). At noncoincident Euclidean separation \(x\), write
\[
C_{\mu\nu}(x)=A(s)\delta_{\mu\nu}+B_R(s)x_\mu x_\nu,\quad s=x^2 .
\]
Rotation covariance and ordinary differentiation give
\[
\partial_\rho C_{\mu\nu}-\partial_\mu C_{\rho\nu}
=(2A'-B_R)(x_\rho\delta_{\mu\nu}-x_\mu\delta_{\rho\nu}).       \tag{1}
\]
Thus at \(x=re_4\), the electric curl components are \(r(2A'-B_R)\delta_{ij}\). The self-dual projection is the usual half-sum with its dual. With a compactly supported separated test \(\phi(s)\),
\[
\int \phi(2A'-B_R)\,ds=-\int (2\phi' A+\phi B_R)\,ds .
\]
This is a one-form-factor extraction, not a numerical derivative. Project the numerator using the matched spin tensor in #946; the free nonnull curl provides an available denominator.

An additional exact approach uses the four separated shell pairings of #946(3), \(A_U=\langle U,A_{\rm flux}\rangle,\ G_U=\langle U,U\rangle,\ A_O=\langle O,q_+K\rangle,\ G_O=\langle O,O\rangle\), with \(A_{\rm flux}=q_-K_{+++}-q_+K_{-++}\). Here pairings include the actual physical reflection/smearing as in #946. At finite cutoff replace each by the corresponding current-shell expression with fixed operator stencils, fixed profiles, common numerator and full vacuum denominator. Define \(\widehat\kappa_N=-A_{U,N}G_{O,N}/(G_{U,N}A_{O,N})\) when defined. This is a diagnostic ratio, not an assertion of exact finite-spacing supersymmetry.

For the finite law with fixed collar and fitted bare coupling \(\beta_N(\delta)\), let \(\mathsf P_N(1)\) denote the plaquette-energy insertion of [Trace action (10)](overlap_trace_action_dec26.md), blob **284a9a4bed0cebab61dec2d7a4937ac08386d964**. For a fixed stencil \(X\), its exact source derivative is \(\partial_\delta\langle X\rangle_N=-\beta_N'(\delta)\langle \mathsf P_N(1);X\rangle_N^{c}\) (use any additional derivative of the stencil if it is not fixed). Hence wherever the ratios and logarithmic derivative exist,
\[
\partial_\delta\log\widehat\kappa_N
=-\beta_N'\left(
\frac{\langle P;A_U\rangle_N^c}{A_{U,N}}+
\frac{\langle P;G_O\rangle_N^c}{G_{O,N}}-
\frac{\langle P;G_U\rangle_N^c}{G_{U,N}}-
\frac{\langle P;A_O\rangle_N^c}{A_{O,N}}
\right).                                                    \tag{2}
\]
Here each numerator is the connected insertion into the corresponding *observable* defining the denominator, not the covariance with a scalar number. At a zero of \(A_U\), use the ordinary quotient rule for \(\widehat\kappa_N\) rather than dividing by \(A_U\). Equation (2) holds for the original normalized finite measure, including saturated configurations; it does not rely on a pointwise massless inverse. Analytic continuation/local integration on a nonzero interval or complex phase must be fixed before using a logarithm integrated over coupling.

Trace action Thm 1(30), Thm 2(31) identify separated trace insertion and the coupling-vs-scale derivative for the charged scalar bilinear at fixed physical period only. They do **not** replace \(\mathsf P_N(1)\) in (2) without a new collision estimate against these four observables. In particular the integrated insertion meets every marked point. New lemma needed: exact mixed \(K,J,O,U\) same-history trace-response contacts, cutoff-first and selected-volume uniformity and nonzero normalizing denominators. The formula is a concrete route that avoids arbitrary weight-\(9/2\) operator fitting.

## 2. Scheme-specific RG criterion and physical two-scale test

With Ward-fixed \(q,J,R\), choose a multiplicative normalization of the single physical spin-2 channel \(O(\mu)=Z_O(\mu,\mu_0)O(\mu_0)\) on the same trajectory; assume the scale derivative exists. Under \(K'=Z_K K\), \(O'=Z_O O\), the two terms in \(qK\) transform by \(u'=Z_Ku/Z_O,\ v'=Z_Kv\). Therefore \(\kappa'=Z_O\kappa\). For \(\mu\,dO/d\mu=-\gamma_O O,\ \mu\,dg/d\mu=\beta_g\), in a fixed autonomous scheme and for \(\kappa\ne0\),
\[
\frac{d}{d\log\mu}\log|\kappa/g^2|=-\gamma_O(g)-\frac{2\beta_g(g)}g.       \tag{3}
\]
Exact one-loop scaling in *this normalization* is equivalent to \(\gamma_O=-2\beta_g/g\) along the interval plus a single reference calibration. If the reader \(J\) changes with scale, its anomalous dimension must be included. A finite \(O'=f(g)O\) shifts \(\gamma'_O=\gamma_O-\beta_g d\log f/dg\) and \(\kappa'=f\kappa\); an all-orders equality is not scheme-independent. A nonzero discrepancy from one loop alone can be ordinary higher perturbative orders, not evidence for effects flat at zero coupling. Holomorphic/Wilsonian and ordinary physical coupling normalizations must not be conflated.

There is a completely specified MOM diagnostic which does not require evaluating a mixed correlator at every scale. Let \(h\) be a fixed smooth positive-time profile, with fixed spin projection and physical adjoint. Set \(h_r(x)=r^{-4}h(x/r)\), \(S(r)=r^8\|O(h_r)\Omega\|^2\). Where \(S(r)>0\), the normalized physical field \(O/\sqrt{S(r)}\) has coefficient \(\kappa/\sqrt{S(r)}\). Assuming \(\kappa\ne0\), the one-loop-scale relation in this MOM scheme holds precisely when \(g_R^4(1/r)S(r)\) is constant. This condition is independent of the arbitrary initial multiplicative normalization of \(O\), though its constant changes with that normalization. The reference \(\kappa\) and known one-loop number still need to agree in this scheme.

Use an actual available physical coupling proxy from [Running witness (23)](overlap_running_witness_dec25.md), blob **fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**:
\[
g_w(r)=\sqrt{-4W_{+-}(r)/W_{\rm a}(r)},\qquad
g_w(r)\log(1/r)\longrightarrow s_*=\sqrt{2\mathfrak b/\mathfrak a}>0.
\]
Define \(g_R^2(1/r)=(4\pi^2/(3s_*))g_w(r)\), matching the donor leading \(4/\beta_q\) convention. Then constancy of the nonzero coefficient ratio over any permitted scale interval is equivalent to constancy of
\[
T(r)=-4S(r)W_{+-}(r)/W_{\rm a}(r).                              \tag{4}
\]
One calibration tests the absolute coefficient; two rigorously disjoint intervals for \(T\) would reject one-loop scaling in this declared physical MOM scheme. All three two-point functions are from the lower-weight hierarchy. Their continuum limits must use compatible physical fits and the same correlation profiles at each scale. If the reference \(\kappa=0\), this test cannot diagnose a nonzero correction. The exact rescaling-invariant descendant norm \(\|q_-O(h)\Omega\|^2/\|O(h)\Omega\|^2\) also tests the physical action without a choice of scalar \(O\) normalization, though it is profile-dependent.

## 3. Ordinary UV literature benchmark, not a lattice determination

In standard perturbative normalization \(a=g^2/(16\pi^2)\), the lowest tensor gluon-transversity operator is the no-derivative symmetric-traceless transverse product of gluon light-ray fields, with equal-helicity circular component proportional to \(F_{++}^2\). It is different from the mixed-helicity stress tensor. The local spin-2 equal-helicity channel has no dimension-four two-fermion mixing. See [Belitsky–Müller, hep-ph/0005028, (3),(10),(13)](https://arxiv.org/pdf/hep-ph/0005028); [Belitsky–Freund–Müller, hep-ph/0008005, (19),(41)](https://arxiv.org/pdf/hep-ph/0008005); [Belitsky–Derkachov–Korchemsky–Manashov, hep-th/0409120, (5.38)–(5.42),(6.1),(6.3)](https://arxiv.org/pdf/hep-th/0409120). The latter sums two cyclic pairs for length two, giving the free-pair energy 6 before subtracting the N=1 field term 3. It is a multicolor derivation; for the one-loop bilinear singlet all color factors reduce to \(C_A\), consistent with the ordinary transversity result.

The transversity convention uses \(dO/d\ln\mu^2=-\gamma O/2\), expansion in \(\alpha_s/(2\pi)=2a\), and signed one-loop beta coefficient \(4T_Rn_D/3-11C_A/3\). An adjoint Majorana is half a Dirac fermion, \(T_Rn_D=C_A/2\). Hence at zero derivatives \(\gamma_O^{(0)}=4C_A(\psi(3)-\psi(1))-3C_A=3C_A\) in that expansion, or
\[
\gamma_O=6C_Aa+O(a^2),\qquad \beta_g/g=-3C_Aa-6C_A^2a^2+\cdots.
\]
For the first two pure SYM beta coefficients see [arXiv:1512.08530, §II](https://arxiv.org/pdf/1512.08530). Therefore the leading perturbative term in (3) cancels. This is a consistency benchmark for an eventual lattice-matched operator, not a proof of the coefficient.

A sharper *provisional MS benchmark* uses the general fermion-color substitution in the two-loop tensor gluon anomalous dimension. The fundamental-Dirac \(j=1\) combination \(19C_A^2/4-9C_A n_f/4+3C_F n_f/2\) becomes \(19C_A^2/4-(9/2)C_A T_Rn_D+3C_R T_Rn_D=4C_A^2\) for one adjoint Majorana. In units \(a^2\) this is \(16C_A^2\). If the MS operator were matched to the Ward-fixed continuum current scheme, then the displayed MS coefficients would give \(-\gamma_O-2\beta_g/g=-4C_A^2a^2+O(a^3)\). But the finite rescaling \(O'=(1-2C_Aa/3)O\) changes \(\gamma_O\) by \(-4C_A^2a^2\), canceling that two-loop discrepancy. Dimensional reduction/SUSY-restoring finite renormalization and holomorphic versus physical normalization can do precisely such work. Therefore the MS arithmetic alone cannot determine a two-loop correction in the requested scheme, much less a genuinely nonperturbative effect.

## 4. Precise open estimate for the actual RG

[Short distance (5)](overlap_short_distance_dec25.md) has errors slower than every inverse power of the reference coupling variable \(x_q\). [Tangent (5)–(6)](overlap_schedule_tangent_dec26.md) proves weak-order-subtracted transport for scalar/axial columns, not the mixed \(K,J\) pair or spin-2 transport. [Common §1](overlap_schedule_common_dec26.md) and [Integration (3)](overlap_schedule_step_dec26.md) choose the stage ratios before the plateau growth; simply increasing the block ratio while retaining that schedule does not turn inverse-block estimates into \(o(x_q^{-1})\).

A targeted sufficient lemma would subtract the tree and odd weak order on the *same signed normalized histories* before truncation, and bound the outer residual from marked pairs by \(C p_s g_s^2 M_{s,q}^{-\eta}\) (low side; corresponding UV superexponential cover). Exact Gaussian weak-field parity gives the formal odd-term cancellation when the source definitions and scalar division respect it, but not the uniform estimate. For \(x_s\ge x_q/2\) use \(g_s^2=O(g_q^2)\); below that threshold derive an exponential scale gain from the actual trajectory, not an assumed uniform bound. In a local window of size \((\log\log x_q)^4\), control the third-order remainder \(O(p_q^C g_q^3)\) and the actual segment norm. If total polynomial/segment losses are \(x_q^{o(1)}\), the summed third-order remainder is \(o(g_q^2)\). These are concrete requirements to prove; none is supplied by the existing qualitative free limit. Extend the marked anomalous spin-\((3/2,0)\) or spin-\((2,0)\) column transport with summable higher-order residual and match the same current/bilinear fits.

Equation (2), the mixed radial correlator and (4) give three complementary lower-weight routes to the real coefficient. The first finite integrated physical coefficient and the exactness decision remain open.

Exact finite algebra check: `python3 -I -B -W error check_overlap_np_coefficient_rg_dec26.py` passes 5221 comparisons (exact rational finite measure quotient/response, radial derivatives and scheme arithmetic); this is not a gauge integral or analytic RG estimate. Independent scope review pending.
