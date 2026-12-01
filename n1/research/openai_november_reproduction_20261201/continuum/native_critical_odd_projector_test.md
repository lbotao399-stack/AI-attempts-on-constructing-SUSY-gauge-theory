# Native critical odd marked-transfer projector: a mixed-current test

This is an exact finite criterion for an X3/X5 lower signal at the **original** thermal time \(t=N/3\), not a proof that the criterion is met by a tuned Wilson mass. Its input is a positive spectral overlap of the **full** original odd mark (both magnetic and electric clover leaves, both coherent components), not rare gauge-field singular values or the positivity of a contact at the cut.

## 1. Common physical thermal space and parity protocol

Use the original one-AP Wilson–Majorana \(T=A^{1/2} K A^{1/2}\) compressed to the exact Gauss-invariant Hilbert space. \(N\) is the temporal and spatial side, \(Z_N=\operatorname{Tr}_{\rm phys}T^N\), and \(\lambda_r>0\) are its eigenvalues. Work at a common cutoff on the prescribed Wilson coupling and at one bare mass, including the mass tuned by the separate Ward problem if it exists. A gauge-invariant odd source column \(B\) has its original marked \(M_B\): use the [native complete two-step source trace (2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_current_defect_20261201/endpoint/complete_source_plane_transfer_defect.md) for the literal clover, and take a common even width \(w\ge2\) if the second mark has extended support. Pad the narrower mark by exact unmarked powers symmetrically on both sides. The factors from the padding cancel against the exterior powers in the trace, so the original currents are unchanged. For example \(B=\chi\) is the original complete clover–gluino probe. A viable trial \(Q\) is the complete zero-spatial-momentum mixed time component \(S_0+A_{\rm mix}T_0\) of the putative supercurrent, with its actual Ward mixing coefficient and cone of physical tests, not an auxiliary free spinor. \(A_{\rm mix}\) is not assumed already known.

Fix an output spin \(\Pi_\sigma=(1+\sigma\gamma_0)/2\) before taking any norm, and an incoming transfer parity \(\pi=\pm1\). Since the marks are odd, \(r,s\) on their two sides have opposite parity; fix the incoming long-arc index \(r\) to parity \(\pi\) if desired. A spatially summed mark preserves spatial translation momentum, so sum over all pairs \(p_r=p_s\); one can retain any specified common momentum subspace without equating spatial momentum zero of the mark with \(p_r=0\). The positive inner product at admitted separation \(u\), in exact original units, is
\[
 (B,C)_{u,\sigma,\pi}
 =\frac{1}{N^3 Z_N}\sum_{r,s:\ \mathrm{parity}(r)=\pi,\ p_r=p_s}
       \lambda_r^{N-u-w}\lambda_s^{u-w}
       (\Pi_\sigma M_{B,rs})^\dagger(\Pi_\sigma M_{C,rs}).
\]
The order means positive overlap of source columns, not a signed \(\gamma_0\) insertion. With no parity restriction, the two slices and both temporal arcs are still present; summing the two parity and two positive spin components recovers the ordinary complete mark norm. A parity-selected correlation can be measured as half the sum/difference of the AP unnormalized source and the same source with a parity operator at the remote unmarked seam, **both divided by \(Z_N\)**. The second numerator is a parity-inserted trace, never a claim of positivity or a normalization by the periodic partition. Reflecting \(\Theta\) at the cut uses the archived native source adjoint/coherent contact prescription. All shifts used below have disjoint fermionic supports and positive exterior arcs, so no boundary collision or absolute Pfaffian replaces any entry.

Let \(U_B(u)\) denote the vector of amplitudes in this ordered \((r,s)\) Hilbert space including the square root of the indicated weight. Put \(E_{rs}=\log(\lambda_r/\lambda_s)\), of either sign. The **exact same** physical vectors and normalization obey
\[
 U_B(u+h)=e^{-h E/2}U_B(u).
\]
This is the thermal transfer energy difference, not the singular spectrum of the four-dimensional Dirac matrix on any gauge background. In a fixed physical time period \(aN=\mathcal L\), the gap cutoff \(\Lambda/N\) equals a physical energy difference cutoff \(\Lambda/\mathcal L\). A small gap is also distinct from small absolute incoming and outgoing energies.

## 2. Positive Ward shift tests the actual gap leakage of the trial

Choose one early separation \(s<t\) and integer \(h\ge1\) with \(s-2h\) above the two-mark overlap threshold and \(s+2h<t\). In particular \(s=\lfloor\theta N\rfloor\), \(h=\lfloor cN\rfloor\) with \(0<2c<\min(\theta,1/3-\theta)\) works cofinally; for instance \(s=\lfloor N/6\rfloor,\ h=\lfloor N/24\rfloor\), and Laurent degree \(D=\lfloor N/96\rfloor\) below keep every measurement safely before \(t\) for any fixed original slab width \(w\). \(h=1\) is the one-step local Ward probe. For trial \(Q\) let \(G_Q(u)=\|U_Q(u)\|^2\), after the same true spin/parity projection. Then
\[
 D_Q(s,h)
 :=\frac{G_Q(s-2h)+G_Q(s+2h)-2G_Q(s)}4
 =\|\sinh(h E)\,U_Q(s)\|^2 .
\]
The amplitude difference is that of two time orientations at a common thermal anchor, \([U_Q(s-2h)-U_Q(s+2h)]/2\). At \(h=1\) it is the centered temporal transfer of the spatially integrated current. A local Ward identity with the original EOM and contact completion may provide a square-norm estimate of this difference. Vanishing of two linear Ward rows against \(\chi\) is **not** an estimate of this positive quadratic norm. All the actual shifted measurements above occur before \(t\).

In particular this is the actual extended-support marked operator of the centered current difference, not a formal derivative of an inverse transfer. With \(M_Q\) of width \(w\), place \(Q\) at the two shifts \(\pm h\) in a common width-\((w+2h)\) slab, so the difference mark is \((T^{2h}M_Q-M_Q T^{2h})/2\), up to the overall sign from the chosen orientation. Subtracting \(h\) from each adjacent thermal *amplitude* exponent exactly compensates the padding: the relative multiplier is \((\lambda_r^h\lambda_s^{-h}-\lambda_s^h\lambda_r^{-h})/2=\sinh(hE)\). This derivation uses only positive powers in the actual operators.

For \(P_\Lambda=\mathbf 1_{\{|E|\le\Lambda/N\}}\) on the same ordered positive space, the complement satisfies
\[
 \eta_Q^2:=\frac{\|(1-P_\Lambda)U_Q(s)\|^2}{G_Q(s)}
 \le \widehat\eta_Q^2
 :=\frac{D_Q(s,h)}
          {\sinh^2(h\Lambda/N)\,G_Q(s)} .
\]
This is two-sided; the equal-gap term remains in the Gram. A corrected contact under reflection at time zero could fake a nonzero norm, but cannot create this early disjoint overlap or imply suppression of the actual trial's off-band part.

## 3. Sharp mixed-angle lower, without assuming a target-time source lower

Let \(U=U_\chi(s)\), \(V=U_Q(s)\) (renormalization amplitudes may be included consistently) and
\[
 \rho=\frac{|(V,U)|}{\|U\|\|V\|}.
\]
If \(V,U\ne0\) and \(\widehat\eta_Q<\rho\), one has the sharp angle bound
\[
 \frac{\|P_\Lambda U\|}{\|U\|}
 \ge \rho\sqrt{1-\widehat\eta_Q^2}
       -\widehat\eta_Q\sqrt{1-\rho^2}\ >0 .
\]
To prove it, rotate the phase so the normalized vector \(U\) has real overlap \(\rho\) with \(V\). In the real form of the complex Hilbert space use two orthogonal subspaces for \(P_\Lambda\) and its complement. If \(\|P_\Lambda U\|/\|U\|=u\) and \(\|(1-P_\Lambda)V\|/\|V\|=\eta\), then \(\rho\le u\sqrt{1-\eta^2}+\eta\sqrt{1-u^2}\); the required bound is the smaller solution, monotone under increasing \(\eta\) up to \(\widehat\eta_Q<\rho\). A two-dimensional real pair with saturation proves sharpness given these data. No assertion is made that the extremizing pair is a physical current.

In particular a convenient sufficient certificate on the **actual** early-time cross row and trial is
\[
 \frac{|(V,U)|^2}{\|V\|^2}
   \ge c\,a^4|Z_\chi(a)|^{-2},\qquad
 \widehat\eta_Q\le q\rho\quad(q<1),
\]
where \(a\) is physical lattice spacing and the \(a^{-4}|Z_\chi|^2\) factor is the usual tree dimension-7/2 spatially summed current normalization, with any independent wave renormalization made explicit. Direct projection and Cauchy–Schwarz then give \(\|P_\Lambda U\|^2\ge(1-q)^2 c\,a^4|Z_\chi|^{-2}\). Since \(t-s<N/3\),
\[
 a^{-4}|Z_\chi(a)|^2 G_\chi(t)
 \ \ge\ a^{-4}|Z_\chi(a)|^2 \|P_\Lambda U_\chi(t)\|^2
 \ \ge\ e^{-\Lambda/3}(1-q)^2 c .
\]
There is no assumption of a target-time Gram lower, and no substituted current denominator. The whole measured early \(\chi\) norm occurs only in \(\rho\); the positive scale comes from its true mixed row and trial norm. This condition can fail due to a symmetry selection rule or disappearance of thermal multiplets. Even exactly conserved unbroken SUSY \(Q\) annihilates its supersymmetric vacuum, so this finite-physical-period argument does not imply the nonzero overlap survives the zero-temperature or infinite-volume vacuum limit. Other native odd trial columns are possible.

There is an implementable multitrial version: let \(V:\mathbb C^k\to\mathfrak H\) collect actual signed-regulator trial columns at \(s\), \(D_V\) be the positive matrix built from their three true mixed-time Grams, and \(G_V=V^\dagger V>0\) on their quotient. Let \(V_0=V G_V^{-1/2}\) and \(D_0=G_V^{-1/2}D_V G_V^{-1/2}\). On any direction \(w\) of the true full current column \(U\),
\[
 \|P_\Lambda Uw\|
 \ge \|V_0^\dagger Uw\|
 -\frac{\|D_0\|^{1/2}}{\sinh(h\Lambda/N)}\|Uw\|.
\]
Thus a cross-Gram singular-value margin gives a simultaneous matrix lower in both electric/magnetic retained source directions without subtracting signed spin rows. Apply separately in the two spin channels; a nonzero signal in one physically admissible channel already gives a lower of the full ordinary norm. For a single target and optimized trial, the existence of a candidate with \(\rho^2>\widehat\eta_Q^2\) is checked by the positive largest eigenvalue of the generalized Hermitian matrix
\[
 V^\dagger U U^\dagger V-\|U\|^2 D_V/\sinh^2(h\Lambda/N)
\]
relative to \(G_V\); a quantitative acceptance additionally tests its magnitude on the physical scale above. This is a finite computation using true pre-target Gram entries, not a spectral property of an arbitrary sampled gauge configuration.

## A finite moment-polynomial certificate that does not assume a supercharge trial

For a fixed physical target direction of the complete \(\chi\), put \(z=\lambda_r/\lambda_s\) and define the positive moment functional
\(\mathcal L(z^k)=G_\chi(s-k)\) on all indicated powers, retaining the same \(\Gamma_0\) and incoming parity choice. Let \(p(z)\) be a real Laurent polynomial supported on \([-D,D]\), with all times \(s\pm(2D+2h)\) admitted and before \(t\). Such a polynomial is a **finite linear combination of actual shifts** of the full clover, \(p(z)U_\chi(s)=\sum_k p_k U_\chi(s-2k)\); there is no numerical gauge-field spectral substitution. Put \(b=e^{\Lambda/N}>1\) and
\[
 W_p(z)=p(z)^2\left(1-\frac{(z^h-z^{-h})^2}{(b^h-b^{-h})^2}\right),\qquad
 M_p=\max_{b^{-1}\le z\le b}p(z)^2 .
\]
For nonzero \(p\), \(M_p>0\). On the closed band \(W_p\le M_p\), outside it \(W_p\le0\). This yields the direct one-sided certificate
\[
 \boxed{\ \|P_\Lambda U_\chi(s)\|^2
   \ge [\,\mathcal L(W_p)\,]_+/M_p,\qquad
 G_\chi(t)\ge e^{-\Lambda/3}[\,\mathcal L(W_p)\,]_+/M_p.\ }
\]
Thus if actual measured pre-target moments provide one \(p\) with positive certificate of scale \(a^4|Z_\chi|^{-2}\), they suffice even without an independent Ward trial. A simple finite upper on \(M_p\) is \((\sum_k|p_k|b^{|k|})^2\). Positivity of the best numerator in a finite trial space is the positivity of the leading eigenvalue of a real symmetric quadratic moment matrix on the coefficient vector. All ingredients involve measured original marked times, and can be enclosed by exact rational inequalities if \(b\) is chosen rational (then the physical band is \(\Lambda=N\log b\)). Sharpness of a polynomial chosen numerically would not certify the input measurements themselves.

## 4. Optional absolute energy filter (needed for a vacuum-oriented claim)

Let \(H=-\log(T/\lambda_0)\) from the native transfer. To require both actual dimensionless energies \(H_{\rm in},H_{\rm out}\le R/N\) as well as small gap, measure for the very same vector \(V\)
\[
 L_{\rm abs}=\sum_{j\in\{\mathrm{in,out}\}}
 \|(I-e^{-hH_j})V\|^2.
\]
These are positive squared heat-shift defects at the two separate cuts. The extra factors \(e^{-hH_j}\) are inserted into the **same** \(Z_N\)-normalized trace of \(T\); they do not introduce a repartition by \(Z_{N+h}\) or a new fermion spin structure. Hilbert–Schmidt matrix coefficients give a union bound
\[
 \frac{\|(1-P_{\Lambda,R})V\|^2}{\|V\|^2}
 \le \widehat\eta_Q^2+
 \frac{L_{\rm abs}}
       {(1-e^{-hR/N})^2\,\|V\|^2},
\]
for the intersection projector. The angle logic then gives actual low absolute-energy **and** low-gap marked overlap under the strengthened test. This refinement is optional for the fixed-temperature target but essential if interpreting gap overlap as a transition near the vacuum.

A sharp check against the genuine known screened regime is immediate: on every sequence for which the audited strict-subpole separated odd-source theorem gives \(G_\chi(t)=o(a^p)\) for all fixed \(p>0\), the positive Laurent certificate \([\mathcal L(W_p)]_+/M_p\) is also \(o(a^p)\) for every such \(p\), **regardless of the sequence of admissible polynomials** (for a fixed \(\Lambda\)). Likewise the mixed two-step certificate cannot have the claimed nonzero polynomial physical scale there. The theorem therefore cannot mistake a large contact norm or a microscopic free-field overlap in that window for surviving macroscopic odd propagation.

On the proved strict subpole window with vanishing separated odd correlators, none of these sufficient conditions can have a nonzero lower on the physical polynomial source scale. Outside it, what remains missing is a native approximate conserved-charge reflected **square** and measurable nonzero mixed overlap, or another actual trial meeting the same positive test, along one tuned trajectory. The cutoff-contact matching is used only to define the reflected domains and not as a lower for an odd propagated state.
