# A scale-integrated, full-Pfaffian lower criterion for a native separated Wilson current

This finite-dimensional criterion is formulated on the full original gauge measure, not on a frozen background, an approximately Gaussian gauge density, or separately reweighted source channels. It gives a genuine lower comparison **if** a source-visible avoided crossing occupies enough of that measure and the complementary signed numerator is controlled. It does not assert these hypotheses on the present ambient Wilson trajectory. That remaining distinction is what the positive sparse-chart obstruction leaves open.

## Exact four-mode source-bearing reduction

Fix \(N\), original AP clocks, \(\beta_N=4\log N\), and a compact real interval \(I\) of a genuine same-history parameter \(s\) (e.g. the bare mass in the legally admitted tuning bracket at fixed \(\beta_N\)). At each \(s\) let \(M_U(s)\) be the original real-orientation Majorana skew matrix at actual gauge field \(U\), and let \(\tilde j_U,j_U\) be the fixed physical source pair at the separated clocks, with all their proper current smearing and link dependence. Let \(d\mathfrak g(U)=e^{-\beta_N W(U)}\,dU\) be the original positive gauge measure. Assume only the genuine original signed partition \(Z(s)=\int\operatorname{Pf}(M_U(s))\,d\mathfrak g(U)>0\) on \(I\); globally positive Pfaffians imply this but are not required. The raw signed numerator is \(n_U(s)=\operatorname{Re}[\operatorname{Pf}(M_U)\tilde j_U M_U^{-1}j_U]\), interpreted by its polynomial Pfaffian cofactor even at a zero. The physical real current is \(J(s)=\int n_U(s)\,d\mathfrak g(U)/Z(s)\).

On any measurable chosen gauge event \(E\), assume one has found an exact, reality-compatible skew splitting with four retained Grassmann modes and an invertible eliminated block on each relevant \(I_U\subset I\). It may depend on \(U,s\), provided its Pfaffian orientation/Jacobian is tracked. Exact congruence elimination supplies a real skew four-mode matrix \(A_U\), the full complementary oriented Pf factor \(a_U>0\), the two transported left/right mark legs \(\ell_U,r_U\), and the complementary contact \(C_U\). In a complex basis use the corresponding reality-compatible real form and take the real part of all contractions. The exact joint expressions are
\[
 \operatorname{Pf}(M_U)=a_U\operatorname{Pf}(A_U),\qquad
 n_U=a_U\operatorname{Re}\big[\ell_U(-*A_U) r_U
                   + \operatorname{Pf}(A_U) C_U\big].
\]
Indeed skew Schur gives the complete induced two-source contact and the exact identity \(\operatorname{Pf}(A)A^{-1}=-*A\) in four oriented orthonormal real coordinates, with \(*\) the oriented two-form Hodge star. For example on the orthogonal standard form \(\operatorname{diag}(aJ_2,bJ_2)\) the star exchanges \(a,b\), while \(A(*A)=-abI\); orthogonal covariance with orientation gives the general identity. No narrow-mode inverse was used before multiplying by the full original Pfaffian.

One candidate resonance with positive Pf on both sides is
\[
 A_U=x_U(s)J+\epsilon K+R_U(s),\quad 0<\epsilon=\epsilon_N,\quad \|R_U(s)\|\le\eta\epsilon,\quad 0\le\eta<1,
\]
where \(J,K\) are two anticommuting self-dual real skew complex structures in fixed oriented four-mode coordinates (or a tracked \(U,s\) frame). In canonical coordinates take \(J_{12}=J_{34}=1\) and \(K_{13}=1,K_{24}=-1\), all other independent entries zero. Then \(A_0^2=-(x^2+\epsilon^2)I,\ \operatorname{Pf}(A_0)=x^2+\epsilon^2\), and the antisymmetric cofactor is simply \(-xJ-\epsilon K\). On \(|x|\le d\epsilon\), interpolation \(A_0+tR\) keeps singular values at least \((1-\eta)\epsilon\). Its original Pf orientation remains positive, with
\[
 (1-\eta)^2\epsilon^2\le \operatorname{Pf}(A_U)
 \le H^2\epsilon^2,\qquad H=\sqrt{1+d^2}+\eta.
\]
The eigenvalue/singular-value statements use the actual four modes only and no assumed property of other Wilson modes. Since the star is a Frobenius isometry, \(\|*R\|\le2\|R\|\). The retained raw numerator accordingly comprises a longitudinal odd term \(x\,L_U(s)\), transverse even term \(\epsilon T_U(s)\), a residue error of magnitude at most \(2\eta\epsilon\|\ell_U\|\|r_U\|\), and the exact \(C_U\) term. Here \(L_U=-\operatorname{Re}\ell_U J r_U,\ T_U=-\operatorname{Re}\ell_U K r_U\). These are defined from the physical induced marks, not independently chosen source vectors.

## Coarea by an actual trajectory crossing, with the full signed numerator

Require that for every \(U\in E\), \(x_U:I_U\to[-d\epsilon,d\epsilon]\) is a \(C^1\) one-to-one crossing with nonzero speed; the crossing center \(s_U\) may vary with \(U\), and all windows are contained in the same physically admissible \(I\). In this local integration set put
\[
 B_U(x)=\frac{a_U(s(x))}{|x'_U(s(x))|},\qquad B_*(U)=B_U(0).
\]
This is the coarea measure of the **true** eliminated Pfaffian through the actual crossing speed. At fixed \(\beta_N\) the Wilson/Haar factor is exactly outside this change of variables. If using a different actual physical trajectory where gauge weight depends on \(s\), include that exact positive factor in \(a_U\), not a reference density.

Assume on each crossing window, with uniform constants, that
\[
 B_*/\kappa\le B_U\le\kappa B_*,\quad T_U\ge t_*>0,\quad
 \|\ell_U\|\|r_U\|\le S_*,\quad |C_U|\le C_*,
 \quad |\partial_x(B_U L_U)|\le L_* B_*,
 \qquad \kappa\ge1 .
\]
It suffices for the last condition to have the indicated mirror-difference Lipschitz bound. Where the speed is differentiable, actual vacuum response can be checked by the exact differentiated complement Pf and the actual speed: \(\partial_x\log B_U=(\partial_s\log a_U-\partial_s\log|x'_U|)/x'_U\). The trace is the complement block trace, with actual orientation lift and any coordinate Jacobian; uniform full vacuum transport by itself does not imply the other hypotheses. Source-leg derivatives likewise retain both exact terms and are not inferred from a mass-independent bare mark alone.

The transverse term minus its residue error gives at least \(2d(t_*-2\eta S_*)B_*\epsilon^2/\kappa\) for \(t_*>2\eta S_*\). Pairing \(x\) with \(-x\) **for the same \(U\)** gives a longitudinal negative bound \(-(2/3)L_* d^3 B_*\epsilon^3\), since \(|(B_UL_U)(x)-(B_UL_U)(-x)|\le2 L_*B_* x\) for \(x>0\). The exact complement contact costs at most \(2\kappa C_*dH^2B_*\epsilon^3\). Therefore with
\[
 \mathcal D=
 \frac{2d(t_*-2\eta S_*)}{\kappa}
 -\epsilon\left(\frac23 L_*d^3+2\kappa C_*dH^2\right)>0
\]
the same-trajectory integrated raw numerator on \(E\) and its \(U\)-dependent windows is at least \(\mathcal D\,\epsilon^2\int_E B_*\,d\mathfrak g\). Its matching resonant vacuum integral \(Z_E\) lies between \(2d(1-\eta)^2\epsilon^3\int_E B_*d\mathfrak g/\kappa\) and \(2d\kappa H^2\epsilon^3\int_E B_*d\mathfrak g\). In particular the comparison uses the same full Pfaffian, and no angular or sign symmetry of the ambient law is imposed.

Let \(Z_I=\int_I Z(s)\,ds\). Write \(p_E=Z_E/Z_I\), the true mass/scale-averaged vacuum occupancy of the crossing region (a probability whenever the full Pf is positive; a positive signed-law ratio otherwise). Assume a bound on the complementary signed raw numerator
\[
 \iint_{\mathrm{outside}\ (E,I_U)} n_U(s)\,d\mathfrak g(U)\,ds
 \ \ge -\,\delta\, Z_E/\epsilon .
\]
Putting together the signed contributions gives the explicit sufficient criterion
\[
 \frac{\int_I Z(s)J(s)\,ds}{Z_I}
 \ \ge\ 
 \frac{p_E}{\epsilon}
 \left(\frac{\mathcal D}{2d\kappa H^2}-\delta\right).
\]
If the right side is positive and bounded away from zero in the physical normalization, there exists an actual common \(s\in I\) (or a sequence arbitrarily near the bound for a measurable family) at which the **original** current has that nonzero lower bound. No independent mass draws for its source and sink occur. In particular when \(t_*,\kappa,d\) are fixed, \(\eta\) and \(\delta\) sufficiently small, \(C_*,L_*\) at most \(o(\epsilon^{-1})\), it suffices to have \(p_E\gtrsim\epsilon\). The condition also allows other physical powers already present in the exact normalized marks by keeping their \(t_*,S_*\) in the formula. For a simultaneous matching theorem, \(I\) and the transported trajectory must be inside the already acceptable gauge/mass normalizations, or one has only a current reading at some admissible mass in the bracket, not exact simultaneous equality to a further target.

## What the crossing alone does not prove

Near the resonance the conditional current looks Lorentzian only after division by the pointwise Pfaffian. In the raw cofactor that enhancement is canceled: over a width \(\epsilon\), the raw transverse numerator is \(O(\epsilon^2)\), whereas the corresponding positive vacuum signal is \(O(\epsilon^3)\). A single favorable configuration or a crossing of the vacuum spectrum gives no bound on \(p_E\); and a transported source can have \(T_U=0\) even if the avoided crossing occurs. This is already concrete in the true flat original Wilson AP comparator: at zero spatial momentum and \(t=\pm\pi/N\) the exact squared singular pencil is \((m+1-\cos(\pi/N))^2+\sin^2(\pi/N)\), with scale \(\epsilon\asymp1/N\) and a real avoided crossing in the same prescribed action, but the literal clover current vanishes identically on a flat exterior because its field strength is zero. Thus neither vacuum positivity, a smooth relative Pf score, nor a genuine AP spectral crossing supplies the physical overlap or the needed annealed occupancy. These are checkable new targets for all-depth source transport, not assumptions hidden in a fixed-field estimator. No claim of ambient X2, X3 or score credit.

## A complementary necessary dilution test

The same calculation gives an absolute upper bound, independent of derivative or transverse-sign hypotheses. If the same windows have \(B_U\le\kappa B_*\) and bounds \(S_*,C_*\), then
\[
 \frac{\left|\iint_{\mathrm{resonance}}n_U\,d\mathfrak g\,ds\right|}{Z_I}
 \le 2d\kappa\,\epsilon^2\frac{\int_E B_*d\mathfrak g}{Z_I}
                 \big(2H S_*+\epsilon H^2 C_*\big).
\]
Indeed \(\|*A\|\le 2H\epsilon\) and \(\operatorname{Pf}(A)\le H^2\epsilon^2\); multiply by the actual window width \(2d\epsilon\). Thus if this resonant region is supposed to supply a nonzero physically normalized contribution and \(S_*,\epsilon C_*\) are bounded, its complement-Pf/speed anchor mass relative to the actual scale-integrated vacuum must grow at least as \(\epsilon^{-2}\). For example, a diffuse comparison \(\int_E B_*d\mathfrak g\le C Z_*\) and \(Z_I\ge c|I| Z_*\), with \(|I|\gtrsim\epsilon\), instead suppresses this contribution as \(O(\epsilon)\), even if every admitted gauge field has some crossing in \(I\). This is a testable distinction between merely finding many favorable spectral points and retaining enough genuinely weighted spectral signal. For several disjoint crossing patches the bound sums their own true anchors; no double-counting of orbit regions or masses is allowed.

The separate exact verifier `check_Wilson_scale_integrated_resonance_current_lower_criterion.mjs` passed 13,160 BigInt exterior/skew cofactor, integrated mirror/contact and original AP Wilson identities. The verification is algebraic, not an ambient computation of the occupancy or complement bound.
Independent review confirmed the coarea constants, same actual mass pairing, original Pfaffian/cofactor and scope; no actual ambient occupancy established.