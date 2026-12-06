# B08.5 shared-link bivector correction: four actual pivots and native Stein contacts

**Supersession.** This corrects the characterization of the outer contrast in B085_NATIVE_BIVECTOR_SHARED_LINK_SHELL.md at draft commit 1383f9187137765a81de3232dae7e0f0ed63ab74. The earlier \(q_p^\mathsf T Gq_{p'}\) formula and angular expansion hold for the **full, uncentered outer \(C_2\)** paired with the one true inner \(C_2\); the outer \(C_2^{\rm ctr}\) named there is different. Its exact definition is in B085_NATIVE_STAPLE_CLIFFORD_PRESSURE.md, “Clifford resolution of the true contrast”: use \(s_f b_{p,f}^{\rm vec}\) at each of four boundary-link incidence pivots \(f\), undo orientation/frame, then average. The pointwise identities and no-score status elsewhere do not change.

## Correct shared-link contrast and genuine identity exterior check

Fix a shared directed link \(e\) of the pair \(p,p'\), and condition on its actual exterior. Write \(s=v_0\), \(v=r\xi\), \(r^2=1-s^2\) in the native rotated staple frame of \(e\). In this common oriented frame, set
\[
 c_{p,e}=\tfrac14\left[s b_{p,e}^{\rm vec}+
      \sum_{f\in\partial p,\ f\ne e}\mathcal T_{f\to e}(s_f b_{p,f}^{\rm vec})\right],
\]
where \(\mathcal T\) is exactly the orientation/sign and adjoint path-frame transport already used to preserve the midpoint contraction, not an independent transporter. The summands with \(f\ne e\) are genuine **moving** staple contrasts; their \(s_f,b_{p,f}\) and frame maps may depend on \(U_e\). The correct ordered term is \(c_{p,e}^\mathsf T G(s,\xi)\,[s b_{p',e}^{\rm vec}+rL_{p',e}\xi]\). The weighted tensor \(G\) retains literal Wilson-modulus resolvents at independent Stieltjes parameters, the source and all contacts, collar, original \(p_A\) or \(D_2\), and original Stieltjes/trace signs. No new normalization is used.

The coincident-pivot part has explicit degrees zero and one in \(\xi\); in particular it contains **no geometric \(r^2\) monopole or quadrupole**. For the other pivots their actual angular dependence must be kept. With \(J(s,\xi)=G(s,\xi)^\mathsf T c_{p,e}(s,\xi)\), the full angular integral is \(s b_{p',e}^{\rm vec}\cdot\int J\,d\sigma+r\sum_a (L_{p',e}e_a)\cdot \int \xi_a J\,d\sigma\). This groups genuine moving-pivot monopoles inside \(J\); it does not imply their disappearance.

On the genuine exterior with all other links identity on the usual hypercubic torus of extents at least three, the moving pivots can be computed exactly. The shared \(e\) has \(b_{p,e}^{\rm vec}=0\) and full chord \(v\). For each of the three other pivots \(f\) on \(p\), \(U_f=1\), and the only nonidentity oriented staple at \(f\) is the staple for \(p\) itself: an elementary square containing the two distinct edges \(e,f\) is unique for these extents. This staple is \(B=s\pm v\); all \(a=k-1\) remaining staples equal one, where \(k=6\) in four dimensions. Hence \(H_f=a+B\), \(S_f=H_f/|H_f|\), and
\[
 s_f\,\operatorname{vec}(S_f^{-1}B)
 =\alpha(s)\operatorname{vec}(B),\qquad
 \alpha(s)=\frac{a(a+s)}{a^2+2as+1}.
\]
Indeed, \(s_f=(a+s)/|H_f|\), and the imaginary part of \((a+\overline B)B\) is \(a\,\operatorname{vec} B\). Unorienting restores the original sign; the moving base frames transport by identity or a power of the one varied quaternion, hence fix its axis. This does not remove any AP seam sign from the complete paths: those signs agree between the two paths of a contractible square and remain in \(G\). Consequently the true four-pivot **outer contrast** chord is \(c_{p,e}=(3/4)\alpha(s)v\); the paired inner full chord is \(v\), with orientations restored consistently in \(G\). The geometric angular monopole of the paired chord tensor is therefore \(\alpha(s)r^2 I/4\) (unless \(r=0\)), not \(r^2 I/3\). This demonstrates exactly why a bare parity rule cannot guarantee vanishing of the genuine contrast, while proving neither nonzero original \(G\) contraction nor absence of cancellation across ordered paths. The formula is for this identity exterior, not for arbitrary moving pivots. Every statement is conditional at the original exterior, with the same actual collar and Wilson factor.

## Native ordered first- and second-order Stein contacts

Use \(X_a F(V)=\frac{d}{dt}F(e^{t e_a}V)|_{t=0}\), \(\kappa=\beta h>0\). Then \(X_a s=-v_a\) and \(X_a v_b=s\delta_{ab}+\sum_k\varepsilon_{akb}v_k\). Write \(\langle\cdot\rangle=\int_{\mathrm{SU}(2)}e^{\kappa s}(\cdot)\,dV\), strictly a conditional unnormalized integral, leaving original exterior Haar and \(Z_A\) unchanged. For the contrast with \(J\) above,
\[
 \big\langle J^\mathsf T(s b_{p',e}^{\rm vec}+L_{p',e}v)\big\rangle
 =\left\langle s (b_{p',e}^{\rm vec})^\mathsf TJ+
     \kappa^{-1}\sum_a X_a[(L_{p',e}^\mathsf TJ)_a]\right\rangle .
\]
This is the exact first-order native contact. In particular derivatives of the moving pivots cannot be deleted. For the full uncentered pair define \(U=b_p^\mathsf T G b_{p'}\), \(K=L_p^\mathsf T G b_{p'}+L_{p'}^\mathsf T G^\mathsf T b_p\), \(B=\operatorname{sym}(L_p^\mathsf T G L_{p'})\), with all constants in the chosen \(e\)-frame. The exact full-source quadratic contact identity is
\[
 \left\langle q_p^\mathsf T Gq_{p'}\right\rangle
 =\left\langle s^2 U+
     \kappa^{-1}(s-\kappa^{-1})\sum_a X_aK_a+
     \kappa^{-1}s\,\operatorname{tr} B+
     \kappa^{-2}\sum_{a,b} X_bX_a B_{ab}\right\rangle .
\]
To see this, zero Haar divergence of every \(X_a\) gives \(\langle v_a F\rangle=\kappa^{-1}\langle X_aF\rangle\). On \(s v_aK_a\), the derivative of \(s\) is \(-v_a\); applying Stein again gives the displayed \(-\kappa^{-2}\sum_a X_aK_a\). On \(v_a v_b B_{ab}\), the structure-constant term cancels against the symmetric \(B\); the derivative of \(v_b\) leaves the precise scalar trace \(\kappa^{-1}s\operatorname{tr}B\) and the next derivative is the ordered one \(X_bX_a\). In particular this is not a cancellation of the monopole. It identifies the exact scalar trace/contact pair that would have to cancel or admit a same-law bound. Noncommuting derivatives cannot be exchanged inside the underlying products by discarding terms.

These equations apply to smooth literal weighted arrays (including the collar and raw mark); sharp spectral interfaces require a weak extension including any boundary/distributional contacts, or a justified regularization limit. For \(G\) containing any actual resolvent \(R_X(t)\), the differentiated factor is \(X_a R_X=-R_X (X_a X)R_X\), where \(X\) here denotes the actual Wilson conditioning operator. At second order use the two ordered resolvent sandwiches with \(X_bX_a X\) accompanied by the negative single mixed insertion. For clarity, if the matrix operator is denoted \(M_t\), then \(X_bX_a(M_t^{-1})= R(X_bM_t)R(X_aM_t)R+R(X_aM_t)R(X_bM_t)R-R(X_bX_aM_t)R\). Source, transported midpoint, raw mark, and collar derivatives all remain by the product rule. Similarly \(X_a h_f=\mathrm{Re}(\overline H_f X_a H_f)/h_f\), so motion of the pivot normalization also enters. The Clifford projectors and AP conventions of the original ordered trace stay unchanged throughout: scalarizing the source before contraction or dropping the \(1/q_0\) and midpoint derivatives does not derive these equations.

The associated executable replay checks 76,962 exact modular algebra/moment identities over 1009, 1013 and 1019. The Haar–Stein identities are tested coefficient by coefficient in \(\kappa\) through order ten for quaternion monomials, and the geometric pivot coefficient is checked separately. This verifies arithmetic and derivative order, not physical source bounds. The moving-pivot source response and native ordered contact and scalar trace estimates after the full original exterior integral are open. No B08.5 credit is claimed.


## Optional Clifford selection on the exact two-curvature layer

For spin-scalar \(R_A(t)=A_t^{-1}\), set \(\delta_t=R_E(t)-R_A(t)\) and \(P_t=R_A(t)C_2R_E(t)C_2R_A(t)\). The exact identity \(\delta_t=-R_A(t)C_2R_A(t)+P_t\) separates the actual linear insertion in the one-\(C_2\) sandwich from terms containing at least two inner \(C_2\)'s. In \(R_EQ_+R'_E-R_AQ_+R'_A\), the precise remainder after extracting both linear terms is \(P_tQ_+R'_A+R_AQ_+P_u+\delta_tQ_+\delta_u\); it is retained, not bounded or omitted. The resolved two-curvature layer (including the outer \(C_2^{\rm ctr}\)) uses only spin-scalar resolvents. Its Clifford partial traces for the outer and inner basis blades \(G_I=\gamma_\mu\gamma_\nu\) and \(G_J=\gamma_\rho\gamma_\sigma\) reduce to the blade \(G_I G_J\) or \(G_JG_I\) at the original \(Q_+\). The actual \([d_\mu,d_\nu]\) expansion has geometric planes equal to its blade labels. For shared-link pairs these labels share that link direction. Thus same-plane pairs see only the **scalar** partial source \(\tfrac14\operatorname{Tr}_{\rm spin}Q_+\), with \(-I\) in the spin trace before the original resolvent minus sign; distinct shared-link planes see only the bivector whose two labels are the two non-common directions, with the original order-dependent sign. No spin-pseudoscalar source appears at this exact two-curvature layer of the shared-link term; the actual higher-curvature remainder need not inherit that statement. It is an algebraic selection rule and does not identify a cancellation between distinct spatial/color orders, give a positive sign for the contrast, or replace the original \(Q_+\).
