# A transverse-stiffness estimator in the actual retained signed law

Let \(V\) be the prescribed outgoing gauge at a native step, with incoming marked-vacuum amplitude independent of \(V\). Incorporate the original gauge and Wilson–Majorana signed Pfaffian, all actual forward noise and tag choices before this step, and any collapsed retained-zero lift/contact built on the incoming histories. The last exact density is the normalized product \(\exp[\kappa\sum_e\operatorname{Re}(V_eQ_e^{-1})]/Z_\kappa^{\#e}\); none of these terms is replaced by a flat-field expectation. Write \(\mathcal Z(V)\) for its signed integral, and suppose \(\mathcal Z(I)>0\). The [prescribed-output subcritical comparison](UNIFORM_DEEP_ANGULAR_SIGN_RESTORATION.md) supplies that premise in its regime. The expression below is algebraic wherever division is valid, not a claim of positivity at a critical trajectory or at a fixed wide-face mass.

Use \(V_e=\exp(A_e)\) near identity with \(\operatorname{Re}\exp A=\cos |A|\). Define \(m_e=\langle \operatorname{Re}Q_e\rangle_I\) and \(b_e^a=\operatorname{Re}(T_a Q_e^{-1})\), where \(T_a\) is an orthonormal imaginary quaternion basis and \(\langle\cdot\rangle_I\) is the normalized signed **actual incoming-history law at output \(I\)**. Global color invariance makes the first score expectation zero. The second link derivative of its exponential's log is \(-\kappa\operatorname{Re}Q_e\,\delta_{ef}\delta_{ab}\), since the symmetrized product of two imaginary basis vectors equals \(-\delta_{ab}\). Thus for \(S_{\rm eff}=-\log\mathcal Z\) the exact link Hessian is
\[
 K_{ea,fb}=\kappa m_e\delta_{ef}\delta_{ab}
       -\kappa^2\operatorname{Cov}_{I}(b_e^a,b_f^b).
\]
This retains both the one-link contact and the nonlocal prediction-score term. In the signed law the covariance is the ordinary quotient-defined connected coefficient, not the covariance of a positive Monte Carlo sampling measure. If the incoming amplitude explicitly depends on the outgoing gauge, its own derivatives and cross covariances must be added; the formula assumes that dependence is absent.

For an axis momentum \(p=q e_\nu\), choose distinct **spatial** directions \(\mu,\nu\), so no spatial-time permutation of the AP seam is required. Assume the exact retained law preserves translations, spatial reflections and spatial permutations at \(V=I\). Use a single color component, or their normalized trace by color invariance. Background gauge invariance implies \(K(p)d(p)=0\) at every nonzero mesh momentum, in bond-centered variables \(d_\rho(p)=2i\sin(p_\rho/2)\). Hence \(K_{\nu\nu}(q e_\nu)=0\); the transverse \(\mu\)-channel obeys the exact contact-cancelled identity
\[
 K_{\mu\mu}(q e_\nu)=\kappa^2[\widehat C_{\nu\nu}(q e_\nu)-\widehat C_{\mu\mu}(q e_\nu)] ,
\]
where \(C\) is the actual score covariance and the common contact cancels by spatial permutations. The corresponding zero-momentum covariance diagonal entries agree by the same permutation symmetry, regardless of whether a finite-volume holonomy term makes \(K(0)\) nonzero.

Using shortest periodic representatives \(r_\nu\), the measurable transverse coefficient is therefore exactly
\[
 \frac{K_{\mu\mu}(q e_\nu)}{4\sin^2(q/2)}
 =\kappa^2\sum_r\frac{1-\cos(qr_\nu)}{4\sin^2(q/2)}
              [C_{\mu\mu}(r)-C_{\nu\nu}(r)] .
\]
The real diagonal Fourier sums use cosine (stationarity makes the diagonal covariances even under \(r\mapsto-r\)); tied shortest representatives give the same cosine. At small nonzero \(q\), this equals \(\frac{\kappa^2}{2}\sum_r r_\nu^2(C_{\mu\mu}-C_{\nu\nu})(r)\) with error bounded by
\[
 C\kappa^2 q^2\sum_r(r_\nu^2+r_\nu^4)\bigl(|C_{\mu\mu}(r)|+|C_{\nu\nu}(r)|\bigr).
\]
Thus it suffices to control the second moment of the **difference** and a finite-volume fourth moment in the actual signed law. A one-variable conditional noise clustering estimate with the fine field held fixed does not supply this moment: the covariance of the two conditional means survives. On the subcritical prescribed-output strip the bounded score products transfer to the positive angular auxiliary with exponentially small restoration error, even after summing polynomially many links or dividing by a mesh momentum squared when \(\kappa\) grows at most polynomially in \(N\). This supplies a signed-normalized measurement, not its small-momentum value or sign. In particular there is no deduction of the physical one-loop or nonperturbative stiffness from the separate central-heat smoothing calculation.

The final-noise stiffness derivative itself has an exact three-point diagnostic. Hold the incoming law, predictions and collapsed lift fixed and vary only \(\kappa\). The normalized constant penalty factors drop out, so the likelihood score is the centered version of \(A=\sum_e\operatorname{Re}Q_e\). Writing \(B_L,B_T\) for the unitary outgoing momentum modes of the vector predictions and \(b_\kappa(p)=K_{\mu\mu}(p)/|d(p)|^2\), differentiation gives
\[
 \partial_\kappa b_\kappa(p)=\frac{2b_\kappa(p)}{\kappa}
 +\frac{\kappa^2}{|d(p)|^2}
 \left[\operatorname{Cum}_I(B_L,\overline{B_L},A)-
       \operatorname{Cum}_I(B_T,\overline{B_T},A)\right].
\]
The third cumulants are in the same prescribed-output signed law. This separates changes to the last noise from changes to the underlying gauge or fermion couplings; along a joint trajectory the incoming-law scores and explicit prediction/mark derivatives must also be included.
