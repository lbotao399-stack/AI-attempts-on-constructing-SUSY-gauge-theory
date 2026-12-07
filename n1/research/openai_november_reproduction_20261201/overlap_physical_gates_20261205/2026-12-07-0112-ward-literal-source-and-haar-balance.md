# Ward: literal two-source embedding of plaquette witness and complete Haar balance

This uses the source convention of main `ward20_source_derivative.md`, particularly (9), (11)–(13), (20)–(21), and the fixed gauge field convention of `ward20_current_and_defect.md` (11), (15)–(20). Keep original half-overlap \(D_m=m+(1-m)D\), positive fine exponent with \(A_U=C D_m(U)\), physical oriented \(p(U)=\operatorname{Pf} A_U\), and true Wilson–Haar/collar factor. The following statement is an exact source derivative in its allowed full row space, **not** a substitution for the unchanged physical \(s,\tau,c\) rows in `ward_mass_response.md`.

## Exact source coefficient and where the nonzero witness occurs

Use the same two-link regular AP chart, reference reset, common root transports and holonomy-polynomial vector field X as in 00:42. Denote the actual reset operator by \(D_f\) at the literal mass m; it is flat and independent of the two variable links in the identity frame. Set \(A_f=CD_f,\ S_U=D_m(U)^{-1},\ T(U)=D_f-D_fS_UD_f\). No inverse is used beyond the positive regular chart. Let \(s_1,s_2\) be original full test columns, carrying the specified spin directions and the same soft AP scalar wave/test used in the earlier zero-jet readout. Color is transported into the reference frame as previously constructed. For root color arguments \(c,d\), make two actual source rows
\[
 r_1(c)=s_1(c)^T A_f,\qquad r_2(d)=s_2(d)^T A_f.
\]
A finite linear combination of such full spin probes realizes the scalar spin readout normalized against the leading spin matrix \(\gamma_\mu\gamma_\nu\gamma_\mu\); this is just linearity in ordinary matrix entries. Denote an unnormalized ordered two-source coefficient by \(P_2(r_1,r_2)\). Positive-exponent contraction gives exactly
\[
 p^{-1}P_2(r_1(c),r_2(d))
 =-r_1(c)A_U^{-1}r_2(d)^T
 =s_1(c)^T C (D_f-T(U))s_2(d).
\]
Here \(A_f^T=-A_f\) is what reverses the first sign. Thus the color-skew part of the dressed physical kernel is **minus** the color-skew part of the physical two-row contraction, with no free term because the fixed reference is color-diagonal at the common root. Insert color arguments \(L_2,L_1\) from the transported plaquette antisymmetric parts and antisymmetrize only those color arguments, preserving the ordered spin/source slots; negative one half of the difference of the two raw \(P_2\)'s is exactly \(p(U)F(U)\), with
\[
 F(U)=\tfrac12[L_2^T\mathcal T(U)L_1-L_1^T\mathcal T(U)L_2]
      =j_T(U)\cdot(L_1\times L_2).
\]
Here \(\mathcal T\) is the chosen spin coefficient of the same T, and its color antisymmetric part is \(\operatorname{ad}(j_T)\). The sign follows from \(v\cdot(j\times u)=j\cdot(u\times v)\). All rows are actual gauge-covariant functions, contracted at one root. A smooth chart cutoff permits this expression to be used as a source test under the original compact integral. The equality of undivided coefficients and its derivatives can equivalently use the complete auxiliary lift (9)–(13) with every differentiated \(Q\), scalar Pfaffian, row and contact/minor; in the present regular chart the raw ordered contraction gives their exact sum. No normalized inverse extension through a zero is asserted.

Because the root paths and reset link staples avoid the two variable links, X does not differentiate \(A_f\) or the transported reference test fields on this chart; it differentiates both \(L_i\) explicitly. The **kinetic derivative alone** means differentiating T while holding those two color arguments fixed:
\[
 X_{\rm ker}F=j_{XT}\cdot(L_1\times L_2),\qquad
 XT=D_f S_U (X D_m) S_U D_f.
\]
This is the preceding polynomial plaquette-commutator witness multiplied by the exact factor \(1-m\): the 23:42 contact reader used \(XT_m/(1-m)\), whereas the literal ordered source derivative contains \(XT_m\). They coincide at \(m=0\); at \(m=O(N^{-1})\) this factor is retained exactly or is covered by the displayed relative error. The sign and undivided saturation are fixed by the above otherwise unaltered source polynomial. The separate derivative of \(p\) is not included in \(X_{\rm ker}F\).

## The source, Haar and original Wilson force terms at the same order

In the common frame put \(\theta=(a,b)\) as in the prior proof, \(u=(a+b)/\sqrt2,\ v=(b-a)/\sqrt2\); \(u\times v=a\times b\). After the exact color-skew selection, both F and its kernel derivative contain only the two-link mixed contrast. The same bridge argument as for \(XT\) gives
\[
 F=\kappa_R |a\times b|^2+
 O\big(R^{-3}(R^{-1}+|m|R+(R/N)^3)|\theta|^4+R^{-3}|\theta|^5\big),\qquad
 \kappa_R=-1/(4\pi^2 M R^3).
\]
The same first term holds for \(X_{\rm ker}F\) since the quadratic mixed T is linear in a, and for \(X_{\rm rows}F=(XF-X_{\rm ker}F)\) since the color wedge is likewise linear in a. Difference of polynomial X from \(a\partial_a\) has order three, and all mixed terms retain the \(R^{-3}\) bridge after fixed derivatives. The degree-five terms have odd parity in the leading Gaussian, so true law stationary moments give \(O(\beta^{-3}R^{-3})\) rather than a relative \(O(\beta^{-1/2})\). These derivative/bound statements are on the true regular chart for \(|m|=O(N^{-1})\) and \(1\ll R\ll N\).

Write \(s=S_W/4\) where \(S_W\) is the canonical Ward note's action, so the original gauge factor is exactly its common constant times \(e^{-\beta s}w\), with the original positive collar product w. The six touching plaquettes per link give \(s=\frac h2(|a|^2+|b|^2)+O(|\theta|^4),\ h=3/2\), and \(Xs=h|a|^2+O(|\theta|^4)\). In Haar coordinates \(\mathrm{div}_{H}X=3+O(|\theta|^2)\). The smooth collar and fine physical Pfaffian have bounded derivatives relative to their positive flat values and zero first jet there by global color invariance, so \(X\log(wp)=O(|\theta|^2)\) on the differentiating chart. Leave these terms in the exact integration identity. For a smooth compact cutoff \(\chi\) equal to one around the identity, with support inside the chart, the complete identity under the original two-link conditional law is
\[
 0=\mathbb E[
 X(\chi F)+\chi F(\mathrm{div}_{H}X -\beta Xs + X\log w + X\log p)].
\]
Equivalently interpret it as differentiation of the smooth undivided source and weighted products, not as division anywhere on the collar zero set. The cutoff derivative terms are exponentially small at fixed sufficiently small chart, by quadratic coercivity.

The common leading signed value is \(\Lambda=\kappa_R\,6/(\beta h)^2=-2/(3\pi^2M\beta^2R^3)\). The Gaussian identity
\[
 \mathbb E_G(|a|^2 |a\times b|^2)=\frac5{\beta h}\mathbb E_G|a\times b|^2
\]
follows by averaging b first, which gives \(2|a|^2/(\beta h)\), and then the three-dimensional Gaussian fourth moment. Therefore the **four separate** leading coefficients in the complete source/force identity are \(+\Lambda\) from kinetic \(XT\), \(+\Lambda\) from differentiating both color rows together, \(+3\Lambda\) from the Haar divergence of the actual compensator, and \(-5\Lambda\) from the original Wilson force. The smooth original Pfaffian and collar scores enter at \(O(\beta^{-3}R^{-3})\), not deleted; all others have the earlier relative \(O(R^{-1}+|m|R+(R/N)^3+\beta^{-1})\) error. This makes explicit why the nonzero selected kernel contribution cannot be promoted alone to a nonzero **complete** Ward residual.

The quantitative identity here uses an **even** gauge-field tangent X and gauge-dependent antisymmetrized external rows. In the unchanged supersymmetry variation (11), each link coefficient \(v_{e,a}(\lambda,\xi)\) is **odd and linear in the original gluino**, for every fixed permitted \(\xi\); it cannot coincide fieldwise with this nonzero purely gauge tangent. The unchanged \((s,\tau,c)\) fit also fixes its local clover rows and two spin traces, not these amputated antisymmetrized test rows. Hence the existence of the above literal source-derivative term is not an identification with unaltered supersymmetric \(Q_\xi\), its complete cubic/linear Ward defect, or \(\mathfrak m\). No cancellation or sign is asserted for other canonical row components without their separate full Wick and contact audit; no ambient or scoring result.
## Exact obstruction in the actual one-gluino Q-contact range

One can go beyond the odd/even distinction by trying to extract the gauge tangent of \(Q_\xi\) with one fermionic equation contact. The positive-exponent Berezin equation (7) turns such a contact into a left fermionic derivative with the displayed \(-C^{-1}\). At the derivation level the gauge component of \(\{\sum_I h_I(U)\partial_{\lambda_I},Q_\xi\}\) is obtained by differentiating \(v_{e,a}\) in (11) with respect to \(\lambda\). A gauge-dependent \(h\) contributes also a **fermionic** derivative from \(Q_\xi h\); it does not alter this gauge-component formula. Consequently along each spatial \(\mu\)-line the left gauge velocity of any finite linear combination of these contact derivations has the exact form
\[
 B_n=k_n+\operatorname{Ad}(U_n)k_{n+1},
\]
where \(k_n\) is a color column at site n; its detailed spinor coefficient is irrelevant, and one may even allow it to be arbitrary. This is the original symmetric two-endpoint normalization; it is also why replacing (11) by its outgoing-only part would change the conclusion. The coefficient \(g/2\) may be absorbed into \(k\), and \(C^{-1}\) from the exact EOM simply changes the permitted test rows.

Base the line at \(n=0\), write \(P_n=U_0\cdots U_{n-1}\), and choose a unit Cartan axis \(c\) fixed by \(\operatorname{Ad}(P_N)\). Define \(z_n=\langle c,\operatorname{Ad}(P_n)k_n\rangle\); \(z_N=z_0\). Then the transported and Cartan-projected left gauge velocities are \(z_n+z_{n+1}\). Thus for even N they have exact vanishing alternating sum:
\[
 \sum_{n=0}^{N-1}(-1)^n\langle c,\operatorname{Ad}(P_n)B_n\rangle=0 .
\]
The chosen variable links are on distinct spatial \(\mu\)-lines because their separation is transverse, so on each line the proposed tangent has exactly one nonzero entry. Root that line at its variable link. Its holonomy axis in the identity-exterior chart is \(c=u_i/|u_i|\) when \(u_i\ne0\). The exact polynomial-tangent velocity at that link is \((\Omega_i+\operatorname{Ad}_{\exp(u_i)}\Omega_i)/2\), with Cartan component \(\langle c,\Omega_i\rangle\). This is generically nonzero: for \(v=0,\ u\ne0\), the first line's component is \(\sin(|u|/2)\), and continuity gives a nonzero open neighborhood with both links active. So the proposed compensated tangent does **not** lie in the one-gluino \(Q_\xi\)-contact range with the exterior held fixed, even if arbitrary gauge-dependent contact coefficients and independent test spinors are allowed. This argument works through any fermion-kernel strata because it is an operator/contact range identity, not an inverted covariance.

A contact-direction realization with the same target Cartan component \(\alpha\) on that link must create Cartan leakage on other links of its line of total absolute value at least \(|\alpha|\), or \(\ell^2\) norm at least \(|\alpha|/\sqrt{N-1}\), directly from the alternating sum. This is a support obstruction, not an estimate of the effect of such leakage on the signed Ward average, and not an exclusion of more complicated higher-source identities or canonical Wick contractions.
