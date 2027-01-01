# Original neutral two-assay scalar constraints: anomaly multiplet and undivided gauge SD

Signed /root/np_coefficient_rg, Dec28. All statements refer to the original fixed physical normalization unless explicitly labeled a raw finite or free coefficient. Primary Algebra blob 5d6e73239bb2937d3225e85794f27910c7446791, Eqs(3),(13)–(18), Corollary2; exact e=0 full separated Ward and selected symmetry from Symmetry3d37f7dc… and Ring4629843c…; Expansion d30933e9051322c756825cefb24e514532ac7276 §4 Proposition1, not just the centered Theorem1. Integration6733e4… §1 retains original smooth collar; Trajectory861e6c… §2(3) actual bare coupling with the collar quadratic shift. Native Clifford fixture #946 blob b0a1aed0d2357ef496437620b7806de3a7bd8747; exact finite Grassmann checker check_np_dim6_neutral_two_assay_native_fierz_dec28.js. Companion spectral obstruction and final centered high hierarchy; no actual neutral VEV or flat vacuum claim.

## 1. Exact scalar Ward constraint in the original same normalization

Use \(\rho=|z|\), \(z=x-y\), and distinguish the anomaly constants \(r_J,\bar r_J\) of Algebra(17) from the distance. Let
\[
 G(z)=\omega(\varphi(x)\bar\varphi(y)),\quad C_{\mu\nu}(z)=\omega(R_\mu(x)R_\nu(y)),
 \qquad \mathcal A=\partial_\mu R_\mu,\quad \mathcal T=\Theta_{\mu\mu}.
\]
At distinct supports all equations below are distribution equations with the physical uncentered products; in e=0 the current Ward numbers vanish and the complete product rule holds. Global centering of the charged fields in the Z4 mixed state does not alter them. R has mean zero by the selected rotation symmetry. In a pure sector any surviving constant chiral means are carried in G and killed by derivatives.

Write \(e=\epsilon_{12}\), \(\dot e=\epsilon_{\dot1\dot2}\). Then \(F=2q_1q_2\varphi/e\), \(\bar F=2\bar q_{\dot1}\bar q_{\dot2}\bar\varphi/\dot e\). Moving two odd variations using the true signed product rule gives
\[
 \omega(q_1q_2\varphi\,\bar q_{\dot1}\bar q_{\dot2}\bar\varphi)
 =\omega(\varphi\,q_1q_2\bar q_{\dot1}\bar q_{\dot2}\bar\varphi).
\]
By \(q_\alpha\bar\varphi=0\) and the exact mixed anticommutator the latter four operators on \(\bar\varphi\) equal \(-a^2\det(\partial_{\alpha\dot\alpha})\bar\varphi\). Algebra(3) and Spin(4) covariance give \(\det(\partial_{\alpha\dot\alpha})=-e\dot e\,\Delta\), hence
\[
 \omega(F(x)\bar F(y))=4a^2\Delta_z G(z),\qquad
 \omega(F(x)F(y))=\omega(\bar F(x)\bar F(y))=0 .
\]
The last two identities move a q or bar q from the first F onto the second. The sign and factor 4 also agree exactly with original Algebra Corollary2, where only the short-distance approximate Ward was then available. Swapping two even scalars and using rotational covariance gives the same mirrored cross function.

Algebra(18) says \(X=-\bar r_J F/a,\ \bar X=-r_J\bar F/a,\ \mathcal T=(X+\bar X)/2,\ \mathcal A=(X-\bar X)/3\). Therefore on separated supports,
\[
 \boxed{\ \omega(\mathcal T(x)\mathcal T(y))=2r_J\bar r_J\,\Delta G,\quad
 \omega(\mathcal A(x)\mathcal A(y))=-\frac89 r_J\bar r_J\,\Delta G,\quad
 \omega(\mathcal T(x)\mathcal A(y))=0\ } .
\]
In particular with \(c=8r_J\bar r_J/9\),
\[
 \partial_\mu\partial_\nu C_{\mu\nu}=c\,\Delta G,
\]
where the sign from \(\partial^x\partial^y=-\partial^z\partial^z\) is essential. This is the actual signed same-scheme constraint between the neutral scalar and axial two-reader programs; no independent normalization of R or \(\varphi\) is inserted.

## 2. What the Ward constraint determines, including original gapped boundary

For the rotationally invariant mixed or scalar vacuum sector, \(C_{\mu\nu}=A(\rho)\delta_{\mu\nu}+B(\rho)n_\mu n_\nu\), \(n=z/\rho\). Thus
\[
 \left(\frac{d}{d\rho}+\frac3\rho\right)
 [A'+B'+3B/\rho-cG']=0 .
\]
On a sector with the conditional mass gap and a scalar vacuum, the R one-point is zero, and \(G\to d=|\omega_\lambda(\varphi)|^2\). The massive separated correlations and their fixed derivative tests decay, so the homogeneous \(C_*/\rho^3\) is absent. Equivalently one can use smooth fixed radial annular tests and integrate the paired distribution at infinity; no UV-limit derivative of an uncontrolled remainder. The exact relation then is
\[
 \boxed{\ c(G(\rho)-d)=A(\rho)+B(\rho)-3\int_\rho^\infty B(s)\,\frac{ds}{s}\ } .
\]
The trace assay is \(H(\rho)=4A(\rho)+B(\rho)\), not \(A+B\). It does not alone determine the right hand side. Without the extra gap/decay condition retain the homogeneous integration term and the boundary data; the local differentiated identity remains exact. All statements use the same selected sector. The nonzero d from the conditional chiral result is already distinguished from the vacuum finite part.

This is a practical actual additional constraint if the full original longitudinal/angular RR functions are measured: it gives the neutral scalar function from them and the known chiral atom. Nonetheless neither the local finite scalar constants nor the two needed vacuum primitive means follow from it alone. On separated points every constant addition to G and every constant scalar \(\delta_{\mu\nu}\) part of C is annihilated by the differentiated relation (and by the stress/trace relations above). The actual physical large-distance boundary values are fixed, not freely changed; the unknown full B integral is precisely the surviving dynamical input. This is not a modification of a physical reader or proposed alternate state. In the complete low multiplet all nontrivial Q variations of the dimension-three bottoms raise weight; a neutral bottom-bottom constant can enter a descendant Ward only through translation derivatives (which annihilate constants). Thus even the remaining low supersymmetry consistency identities do not set either local dimension-six scalar finite part. The higher field identities and exact scalar contact records must be supplied separately. Running and higher-weight scalar coefficients are retained in the original expansion; no claim that the actual unknown scalar is literally a constant independent of running before its fixed-reference definition.

## 3. Actual color assay and exact local bare adjoint Fierz

To identify the two independent no-line directions use the literal native Clifford blocks in #946:
\(C=\operatorname{diag}(-J,J)\), \(J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}\),
\(\gamma_i=\begin{pmatrix}0&-i\sigma_i\\i\sigma_i&0\end{pmatrix}\),
\(\gamma_4=\begin{pmatrix}0&I\\I&0\end{pmatrix}\).
Let \(L_\mu=(C\gamma_\mu)_{+,-}\). Direct multiplication yields
\(\sum_\mu(L_\mu)_{\alpha\dot\alpha}(L_\mu)_{\beta\dot\beta}=2J_{\alpha\beta}J_{\dot\alpha\dot\beta}\).
For actual typed raw X letters define \(M^{ab}=J_{\alpha\beta}X_\alpha^aX_\beta^b,\ \bar M^{ab}=J_{\dot\alpha\dot\beta}X_{\dot\alpha}^aX_{\dot\beta}^b\), both symmetric in color. Put \(A_6=(\operatorname{tr}M)(\operatorname{tr}\bar M), B_6=\operatorname{Tr}(M\bar M)\), \(X_6=A_6-B_6\). Then a single spin-letter crossing and the SU2 color identity yield the exact polynomial identities
\[
 \sum_{\mu,c}\big(\epsilon_{abc}X^a_+ L_\mu X^b_-\big)^2=-2(A_6-B_6),\qquad
 \sum_\mu\big(\sum_a X^a_+ L_\mu X^a_-\big)^2=-2B_6 .
\]
The raw mass products \((X_1\cdot X_2)(X_3\cdot X_4)=A_6/4\). In the raw R convention \(-X^TC\gamma_\mu\Gamma X/4=\frac12\sum_a X^a_+L_\mu X^a_-\), contracted square is \(-B_6/2\). These constants are the exact **raw no-line** algebra, not replacements for the actual observed physical field normalizers. The original mass fields are \(\mathsf M_\pm\) by Algebra Lemma2; the actual physical R is fixed by Algebra(17) and its previously accepted literal current normalization. Use their complete history factors and actual moving-to-fixed inverse in the two-reader application. Independent finite color directions remain after nonzero scalar factors. Exact integer-complex Grassmann checker replay: A6 has9 monomials, B6 has15, adjoint square18, neutral singlet square15, both identities and Clifford contraction PASS. This also verifies the sign of the canonical gauge-current-square primitive \(J_{\rm adj}^2=-2X_6\) in the declared raw units, before conversion to the canonical physical \(\lambda\) normalization.

## 4. Exact actual gauge-fermion SD without dividing the collar

At finite original admissible cutoff and period, let \(w_g(U)\) denote the actual bare gauge density, including Wilson coefficient and **whole smooth collar**, and \(e^{\mathcal B(U,\psi)}\) its original Majorana Grassmann density (positive-exponent convention). Fix one left-Haar generator \(d_i\) on one microscopic link, and set \(j_i=d_i\mathcal B\). For the exact full unnormalized Berezin/Haar integral, integration by parts at this one link gives
\[
 0=\int e^\mathcal B\big[w_g(d_i j_i+j_i^2)+(d_iw_g)j_i\big],
 \qquad
 0=\int e^\mathcal B\big[d_i^2w_g+(d_iw_g)j_i\big].
\]
The first is the derivative of \(w_ge^\mathcal B j_i\), the second that of \((d_iw_g)e^\mathcal B\). The original gauge factor is smooth and zero-supported outside its admitted collar; use its smooth zero extension and actual gapped D chart on support, so this is an undivided Haar identity, not integration of a singular derivative of \(\log w_g\). Thus, with the same original nonzero vacuum denominator,
\[
 \boxed{\ \omega_{\mathrm{bare}}(j_i^2)=Z^{-1}\int e^\mathcal B\big[d_i^2 w_g-w_g\,d_i j_i\big]\ } .
\]
Sums and fixed scalar profiles multiply the identity literally. On the intact positive collar only, writing \(f_i=-d_i\log w_g\), the right hand is \(\omega(f_i^2-d_i f_i-d_i j_i)\), but this notation must not be used to omit weighted boundary/seed companions. The second derivative of the actual gauge weight includes the physical collar as well as Wilson, and \(d_i j_i=d_i^2\mathcal B\) is the actual overlap second link-derivative fermion bilinear. This is the scalar contact required when a full gauge equation is multiplied by a current or force. No assumption of an individually centered product, no inverse Pfaffian and no replacement by a classical gauge-force square.

After appropriate ordinary local continuum normalization and **only** under the exact full centered/source/receiver comparison, the leading adjoint current-square direction is the Fierz \(X_6\) just computed. The exact SD formula itself holds on all finite admitted configurations after integration. It does not set the square to zero: the unknown force-square and link-second-derivative scalar remain. The latter is a coincidence contact and must be transported with the original source before applying a Ward deletion. A global stress trace/vanishing vacuum energy is not a link-Hessian/force-square identity, and the original axial anomaly supplies no equality of these two distinct uncentered scalar records. Therefore using a full gauge EOM merely identifies the same primitive direction via its complete SD representative; discarding the two compensating terms would give a false inference on its uncentered value.

## 5. Exact original uncentered scalar-assay equation and remaining supplier

Let \(\mathcal C_1(\rho)\) and \(\mathcal C_2(\rho)\) be the two ORIGINAL separated rotated smooth unit-integral profile clusters (physical \(\varphi\bar\varphi\) and contracted \(R_\mu R_\mu\)), not coincident products. Apply Expansion §4 Proposition1 through total weight six to their actual uncentered merged arrays, with their exact one-label scalar conventions and the required physical engineering powers. Let their actual scalar records be \(N_i(\rho)\), compact vectors \(D_i(\rho)\). In fixed original physical units the resulting empty-word estimate is
\[
 \omega(\mathcal C_i(\rho))=N_i(\rho)+\mu(D_i(\rho))+O(\rho^{1-\varepsilon}),
\]
with the same selected functional, \(\mu(V)=\omega(O(V;\psi))\) for a fixed unit-integral probe (translation invariant). Keep the original representatives. Write each complete \(D_i\) as the lower-weight/derivative/Q/null/profile block \(D_i^{\rm rest}\) and two primitive coefficients in a fixed admissible complement \(V_1,V_2\). In the **uncentered** program the expectation of the rest is its actual affine scalar graph, including the original literal Q/SD/derivative compensation; it is **not** legitimate to set it zero on the basis of a centered quotient. With
\[
 L_i(\rho)=N_i(\rho)+\mu(D_i^{\rm rest}(\rho)),\quad
 D_i-D_i^{\rm rest}=\sum_j W_{ij}(\rho)V_j,\quad
 m_j=\mu(V_j),
\]
the two actual measurements obey
\[
 \omega(\mathcal C_i(\rho))-L_i(\rho)=\sum_j W_{ij}(\rho)m_j+O(\rho^{1-\varepsilon}).
\]
The literal two-color no-line reads in §3, the original full moving high Gram/reference comparison and its finite primitive quotient prove the leading matrix in its moving units is invertible. The original high normalized forward/inverse engineering, together with the actual nonzero mass and R unit factors, gives subpower control of the finite fixed complement inverse at weight six; equivalently one may first solve in moving coordinates with the full actual scalar rest and reanchor through the exact ordered inverse. Thus these two ORIGINAL uncentered scalar measurements with full \(L_i\) records would determine the two means. This is the appropriate necessary data, rather than a new scalar convention or a fake nonzero witness.

The separated exact anomaly identity from §1–2 constrains the measurements as functions of distance, and the exact microscopic gauge SD from §4 constrains an alternative representative of their adjoint-quarter direction with its own second-derivative scalar contacts. Neither supplies the missing \(L_i\) values or a sign for the resulting neutral primitive means. Same-chiral \(\Phi_0\) has q-closed local coefficient and permits the prior A/P transfer; these neutral mixed assays do not share that closure. This is the concrete unresolved absolute scalar problem. No uncentered VEV or genuine flat correction to the fixed vacuum qO rule, and no gate/score claim.


## 6. Exact transverse remainder form of the two-assay constraint

In the same conditional gapped scalar sector, define the decaying longitudinal potential on \(\rho>0\) directly from the actual neutral scalar correlation:
\[
 L'(\rho)=-\frac{c}{\rho^3}\int_\rho^\infty s^3(G(s)-d)\,ds,\qquad
 L(\rho)=-\int_\rho^\infty L'(s)\,ds.
\]
The integrals converge for every \(\rho>0\) by the sector gap. Differentiation gives \(\Delta L=c(G-d)\). No arbitrary extension at the coincidence is part of this definition. From §2, \(\partial_\nu C_{\mu\nu}=c\,\partial_\mu G\) on separated supports. Therefore the **actual** tensor
\[
 C^T_{\mu\nu}=C_{\mu\nu}-\partial_\mu\partial_\nu L
\]
is transverse there, and satisfies the exact scalar identity
\[
 \boxed{\ H(\rho)-c\big(G(\rho)-d\big)=\sum_\mu C^T_{\mu\mu}(\rho)\ } .
\]
This is a useful physical decomposition of the two ORIGINAL assays: their nontrivial uncentered local finite parts can be regarded as a longitudinal scalar part and one transverse-current scalar part. The longitudinal part is determined from the full neutral scalar function, not just its zero-energy atom. The transverse current part is an independent actual correlation; conservation only annihilates its divergence, not its trace or its local finite part. If one uses the Källén–Lehmann representation, the decaying L is the actual massive scalar spectral transform with weights rescaled by \(c/s\), with no mass-zero division (d removed and sector gap). No assertion on the positivity sign of a separately subtracted transverse local coefficient is needed.

Applying the actual original scalar records to this relation gives the same exact linear combination of the two measurement equations of §5, now identified with the original transverse scalar finite part and the known d. It is not a numerical determination: the transverse local scalar record and the longitudinal positive-energy finite part are still unknown. Neither stress conservation/translation normalization nor the exact trace-anomaly equation fixes the full transverse spectral weight. Contact terms at concurrence must remain their own original local scalar records; the displayed separated tensor relation cannot be extended as a distribution at z=0 by discarding them.


## 7. Actual scalar-read transport shows precisely why weak asymptotics cannot fix the two fixed means

This is an exact statement about the original linear scalar constraints and ordered field transport, not a construction of distinct physical states. Short(3),(4) defines the uncentered field (all named scalars subtracted as specified) and gives exact moving-to-fixed linear equality. Symmetry's \(I_q=a_r^{-4}\mathcal L_{q,r}^{-1}E_q\) and the literal profile \(\psi^{(q)}(x)=\psi((x-z)/a_q)\) therefore imply that the mean of this moving thin field is
\[
 \omega(O(I_qV;\psi^{(q)}))=a_q^4\,\mu(I_qV)\int\psi
\]
in the original prescription. The affine local scalar graph of the exact lower/Q/derivative/null compensations is held fixed, not changed. Take the difference \(\ell\) of two putative solutions of the **linear** mean constraints on these coordinates, annihilating the complete lower and discarded blocks. The proved rank-two centered primitive scalar quotient means the already identified lower/derivative/Q-image/null linear mean constraints alone admit two independent directions of such a difference (if their affine scalar right hand values are given consistently). This does not include a hypothetical numerical value of the new undivided SD right hand: if actually evaluated, that would be an additional constraint. Nor does the dimension count exclude future identities outside the proved finite Ward packet. This is only linear algebra of the constraints, not a claim that there exist two positive overlap measures or that any actual field can be redefined.

The actual moving difference then transports homogeneously:
\[
 \delta m_q(V)=a_q^4\,\ell(I_qV)\int\psi .
\]
For the weight-six component of \(I_q\) the printed engineering upper bound is \(M_{0,q}^{4-6+\varepsilon}\); all lower components are killed by \(\ell\). Consequently
\[
 |\delta m_q(V)|\le C_\varepsilon a_q^{6-\varepsilon}\|\ell\|\,|V|.
\]
Conversely, on the exact high primitive quotient the inverse engineering bound of the actual complete field transport gives the corresponding lower operator singular value \(c_\varepsilon a_q^{6+\varepsilon}\), in fixed finite norms. There is no independent scalar fitting at each q: these two unknown fixed linear means propagate through the exact ordered map. In particular **all** ordinary weak asymptotic estimates of the moving normalized scalar data, to any fixed power of \(g_q\), are insensitive to these homogeneous directions, since \(a_q^{6-\varepsilon}=o(g_q^k)\) for all fixed k. This argument uses the actual original field transport, not a model spectral law. It identifies the two independent numerical vacuum inputs that an absolute original scalar ledger/terminal-state calculation must fix; it does not license assigning them arbitrarily in the selected theory. Exact full uncentered scalar measurements, or an exact further Ward identity with nonzero projection on this two-dimensional complement and known affine scalar right hand, are needed.

The exact primitive Wilson coefficient computed in the companion multiplies this very transported fixed scalar input in the vacuum reader. Its existence/nonzero coefficient is separate from whether the two unknown numbers, in that actual selected vacuum, give a nonzero vacuum correction. The anomaly constraint and undivided SD above are genuine extra exact identities, but either differentiate the two undetermined local finite constants or substitute another representative with an undetermined scalar contact. No missing absolute scalar value has been silently absorbed into a centered convention.
