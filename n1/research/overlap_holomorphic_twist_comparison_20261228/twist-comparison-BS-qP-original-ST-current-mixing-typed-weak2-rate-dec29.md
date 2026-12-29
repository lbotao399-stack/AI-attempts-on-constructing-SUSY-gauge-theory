# Original physical S,T current mixture: selected qP typed rate removal and exact spectator shell

This supplies a direct binding to the original current normalization (not a new phase or source choice), with a narrow conditional high coefficient criterion. Primary immutable **Short** \(d15ad761d9ce7ffdf0b246d21c0c47e56441c27b\) §6 (21), Theorem4; **Physical charges** \(3748d6370edb846beba2f360eb611057151418b2\) §1–2 (1)–(9), Theorem1(c); **Phase** \(74ff4c73469dbef9ecc1b11e5e54a8da1c763000\); **Separated current** \(c7243f773b7215c5e43a3654569860108ad099b8\). The same actual common A selected state, finite current references and separated charge normalization are understood. No assertion of unrestricted coincident current action.

## 1. Literal actual current and its rate limitation

Short defines
\[
 S_\mu=\gamma(F)\gamma_\mu X,\quad
 T_\mu=\sum_\nu F_{\mu\nu}\gamma_\nu X,\quad \gamma(F)=\tfrac12\sum_{\rho,\sigma}F_{\rho\sigma}\gamma_\rho\gamma_\sigma.
\]
For one chirality its actual normalized moving current is
\(J_\mu^{u_\infty}=\Lambda_q O^{[q]}((\sigma_q S+\tau_q T)_\mu)\), \(|\sigma_q|^2+|\tau_q|^2=1,\Lambda_q>0\). Theorem4 gives \(|\tau_q|\le C_{\mathsf u}e^{-(\log x_q)^{\mathsf u}}\) for each \(\mathsf u<1\). This tends to zero but does not by itself give \(\tau_q=o(g_q^2)\) on the prescribed logarithmic weak trajectory. Physical charges fixes the actual scale \(a>0\) of the original iterated flux and \(J^{\rm ph}=a^{-1/2}J\); its (9) says \(a/s_q\to c_0=16\pi^4\kappa\kappa'\) with \(s_q=|\Lambda_q\sigma_q|^2 a_q^{-1}\widehat S_q^{-2}h^{-2}\) and \(\kappa,\kappa'=1/\pi^2\) in its free physical normalization. Its Theorem1 gives the canonical normalized free current correlation, not this entire weak2 high source. The original phase is kept separately and is not replaced by an arbitrary sign. Thus one must not silently set \(\tau_q=0\) at finite q, or divide its convergence error by \(g_q^2\) without a typed vanishing theorem.

## 2. Exact local spectator shell for T

In the ordinary free canonical sector with \(G(x)=1/(4\pi^2|x|^2)\), \(\Delta G=-\delta\), take a fixed compact radial shell profile f identically one in a root neighborhood. The exterior homogeneous spin jet \(X_k\) obeys \(\Delta X_k=0\) and \(D X_k=0\), \(D=\gamma\cdot\partial\). All actual current overall physical factors are omitted equally for S and T in the following ratio. The gauge spectator kernel at root is the free curvature-gauge contraction, with
\(\langle F_{\mu\nu}(x) A_\kappa(y)\rangle\) proportional to \((\partial_\mu\delta_{\nu\kappa}-\partial_\nu\delta_{\mu\kappa})G\). A global sign from the opposite derivative endpoint multiplies both rows and does not change their ratio. In the convention with S local \(+\gamma_\kappa X\),
\[
 B_\kappa^{S}=(D\gamma_\kappa-\partial_\kappa)G*D(fX)
             =\gamma_\kappa fX+\partial_\kappa D G*(fX)
             \equiv \gamma_\kappa X
\]
in the neighborhood modulo the true gradient. Here \(D(fX)=\gamma_\mu(\partial_\mu f)X\), exactly by Weyl.

The T source in the same sign convention is
\[
 B_\kappa^T=\gamma_\kappa\partial_\mu G*((\partial_\mu f)X)
              -D G*((\partial_\kappa f)X).
\]
Expand the derivatives of fX retaining the spectator derivative, not a scalar or an assumed Ward zero. Modulo the true gradient \(-\partial_\kappa D G*(fX)\), this becomes
\[
 -\gamma_\kappa fX-\gamma_\kappa G*(\partial f\cdot\partial X)
       +D G*(f\partial_\kappa X).
\]
Spherical harmonic projection in four dimensions gives the following exact local identities. For a radial source \(s(r)X_k\) supported outside the local neighborhood, the interior coefficient of \(G*(s X_k)\) is \(X_k/[2(k+1)]\int r\,s(r)dr\) (Gegenbauer expansion at the smaller radius, or the regular radial Poisson equation with decaying exterior solution). Since \(\partial f\cdot\partial X_k=k f'(r)X_k/r\), this yields \(-kX_k/[2(k+1)]\). For the second term \(\partial_\kappa X_k\) is harmonic of degree \(k-1\), zero for \(k=0\); near the root
\[
 G*(f\partial_\kappa X_k)
 =-{|x|^2\partial_\kappa X_k\over4(k+1)}+C\partial_\kappa X_k .
\]
The free Weyl equation kills the derivatives of the harmonic and boundary components in \(D\), leaving exactly \(-(\gamma\cdot x)\partial_\kappa X_k/[2(k+1)]\). Thus
\[
 B_\kappa^T=-{k+2\over2(k+1)}\gamma_\kappa X_k
 -{(\gamma\cdot x)\partial_\kappa X_k\over2(k+1)}
 +\text{true gradient}.
\]
Since \(\partial_\kappa((\gamma\cdot x)X_k)=\gamma_\kappa X_k+(\gamma\cdot x)\partial_\kappa X_k\), we obtain
\[
 B_\kappa^T\equiv-\tfrac12\gamma_\kappa X_k=-\tfrac12 B_\kappa^S.
\]
For k=0 the constant itself can be represented by a local gradient; the formula is understood modulo that same gradient. For every k this is a statement about the fixed radial shell local jet, not conservation of T (T is not conserved). To discard the longitudinal component in a qP calculation one must pair it with the true external/endpoint gauge response on the complete covariant source, as in the prior pure-gradient Ward note. The actual physical current combination therefore has the local canonical spectator factor \(\sigma_q-\tau_q/2\), after the original overall normalization/phase. It is not necessary to demand the T contribution vanish at the level of an individual gauge-only kernel.

## 3. Typed weak2 rate removal for the ACTUAL S,T mixture

Keep the earlier selected pure-three-spin δR component \(c_2^0c_{22}^1c_{111}^2\), with the actual fixed normalized detector and full lower/receiver Gram prescribed beforehand. The input P has one curvature and two spin slots, each spin derivative degree at most1; S and T each have one curvature and one spin. The already checked P spectator allocation identity is independent of curvature duality and of the current gamma tensor: to get the selected three-spin component at zeroth gauge grade all three spin slots would have to remain untouched. The current spin would have to supply \(c_{111}\) (the only degree2 spin jet), leaving P's spin pair \((c_2,c_{22})\), which is absent in both PA and PB for every literal placement. Contracting a spin pair reduces the number of outgoing spin slots and cannot feed the three-spin component. Thus the literal zeroth pure-three-spin monitor is zero for T as well as S, even though T has additional curvature duality components and is not itself conserved. Do not infer zero on the whole scalar or arbitrary unprojected cochain block.

In a genuine complete restored first-positive weak program there is also exact gauge parity: the base two gauge slots get one additional gauge from a normalized first nonlinear source, or an odd cubic gauge interaction, or one gauge-spin vertex; flat contractions remove pairs. A pure-three-spin output has no gauge slots, hence the first-positive coefficient vanishes. This requires the *entire actual grouped program*, including lower/profile, compact inverse and any zero-grade field changes, and the fixed typed detector. It is not a license to drop an inverse term or raw counterfield before proving the complete parity.

Suppose the actual same-source high weak2 program supplies these exact typed zero-degree and first-degree vanishings for both original current rows, and the remaining normalized marked response matrices \(g_q^{-2}M_S(q),g_q^{-2}M_T(q)\) are uniformly bounded (including actual high lower/receiver/compact restore), with actual S second coefficient converging if a numerical comparison is claimed. Then
\[
 g_q^{-2}(\sigma_q M_S(q)+\tau_q M_T(q))
 =\sigma_q g_q^{-2}M_S(q)+o(1)
\]
solely from \(\tau_q\to0\). No stretched-log to weak2 rate upgrade is needed. The phase and overall current unit from §1 are the same multiplicative factors of this typed response, not separate retunes. In the current spectator subchannel the explicit local T/S factor provides another precise reduction; in the current-responding subchannels the typed bound remains the reason the limiting mixture error vanishes.

This does not prove the actual high weak2 matrix or its proper local/outer bounds, the complete receiver's typed zero/first coefficients, or the value of S's selected response. In particular it does not replace the earlier conditional second-order flat current symbol rate by an unproved actual high source: original J's τ mixture is now precisely accounted for provided the complete typed weak program holds. The unproved local/relative EOM and high marked covariance/receiver, regulator and quantum diagrams remain. No physical qP/Q2 coefficient or rubric change.
