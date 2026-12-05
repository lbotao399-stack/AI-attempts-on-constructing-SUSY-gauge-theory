# Literal absolute-mark Gibbs trajectories: remove fixed-exterior small denominators

This is a finite-trajectory transport theorem for the **actual literal absolute-source law**, with true AP overlap, both ordered source arcs, all terminal contacts, positive physical microscopic masses, and the unchanged Wilson/collar gauge measure. It does not compare distinct stationary laws, prove mixing, or change the score. The source-only intermediate below is a measure-theoretic comparison on the same gauge histories, not a replacement physical regulator.

Let \(T_m>0\) be the actual shifted terminal Pfaffian on positive masses, \(\nu_m=T_m\,d\mu_g/Z_m\) its actual normalized top law, and \(J_m=n_m/T_m\) the original real cross-reader in literal units. Let \(H_a=\nu_a|J_a|>0\) and \(\mu_a=|J_a|\nu_a/H_a\) be the true literal absolute-source law at the initial mass. Denote by \(\mu_b\) its corresponding actual \(b\)-mass law. For a fixed block of \(k\) links, the earlier true conditional \(T_b/T_a\) score bound gives log-likelihood oscillation at most \(\omega=C|\log(b/a)|(k\log N+r+N^{-2})\) when only those actual links vary and the exterior and original terminal rule are fixed.

## Actual source-weighted heatbath comparison after averaging the exteriors

Consider a finite sequence of predetermined blocks \(B_i\), or one sampled independently of the gauge history (condition on that schedule). From the common start \(\lambda\), compare trajectories resampling each block with its true conditional absolute law at \(a\) or \(b\), leaving the complement exactly as present in the history. Write them as \(\mathbb P_a,\mathbb P_b\). The defining prescription is on exteriors of positive conditional mass, which is where each stationary absolute law lives. For a common-start experiment, an exterior of zero conditional \(b\)-source mass can be sent to a common stopped state for both the \(b\)-kernel and the intermediate below. Equivalently choose the same harmless completion there. The comparison bounds the probability costs of this convention; it is not an assertion that an unsupported conditional transition has a unique law.

The only intermediate \(\widetilde\mu\) has weight \(T_a|J_b|\) under the original gauge measure. Its conditional uses the original **physical \(b\) source** on the same fields, but the \(a\) top only for the comparison. For an exterior \(e\), put \(H_a^e=\nu_a^e|J_a|\) and \(d_e=\nu_a^e\big||J_b|-|J_a|\big|\), with \(\nu_a^e\) the actual \(a\)-top conditional. On \(H_a^e>0\), normalization and the total variation triangle give \(d_{\rm TV}(\mu_a^e,\widetilde\mu^e)\le\min(1,d_e/H_a^e)\); this remains valid if the intermediate exterior is unsupported because then \(d_e=H_a^e\). Crucially,
\[
 \mu_a^{\rm ext}(de)=\frac{H_a^e}{H_a}\nu_a^{\rm ext}(de),
 \qquad
 \mathbb E_{\mu_a^{\rm ext}}d_{\rm TV}(\mu_a^e,\widetilde\mu^e)
 \le \frac{\nu_a\big||J_b|-|J_a|\big|}{H_a}
 =:\Delta_{\rm src}.
\]
The exact denominator cancellation integrates \(d_e\) over \(H_a^e>0\); adding the remaining nonnegative mass only gives the displayed upper. Thus arbitrarily small true exterior source normalizers cost no uniform reciprocal bound.

For base start \(\lambda=\mu_a\), every base prefix is stationary because each fixed-block heatbath separately preserves \(\mu_a\). Telescoping path laws by keeping the base prefix and the comparison suffix bounds \(d_{\rm TV}(\mathbb P_a,\widetilde{\mathbb P})\le s\Delta_{\rm src}\) for \(s\) steps. More generally a start \(\lambda\le C_0\mu_a\) preserves this domination at every base prefix and gives \(C_0s\Delta_{\rm src}\). Predictable state-dependent block selection need **not** preserve that domination and is not covered without a separate bound.

If the global source-only relative entropy \(D_a=D_{\rm KL}(\mu_a\|\widetilde\mu)\) is finite, one can improve the source accumulation: its expected conditional block KL under \(\mu_a^{\rm ext}\) is at most \(D_a\) by the disintegration chain rule after subtracting the exterior marginal KL. Thus the path entropy, from the same start and under the same base-stationarity/domination argument, is at most \(C_0sD_a\), giving TV at most \(\sqrt{C_0sD_a/2}\). This is an optional source ratio to bound, not a hidden integrability assumption in the TV result. In original units
\[
 D_a=\log\frac{\nu_a|J_b|}{H_a}
      +H_a^{-1}\nu_a\!\left[|J_a|\log\frac{|J_a|}{|J_b|}\right],
\]
whenever finite; zeros of the new literal mark can prevent using it.

For bridge-to-\(b\) comparisons the literal \(|J_b|\) is the same in both conditional densities. Their local likelihood ratios therefore have the original top score log oscillation \(\omega_i\) independently of the mark's gauge variation or normalization. The actual conditional second-moment martingale gives \(\chi^2(\mathbb P_b\|\widetilde{\mathbb P})+1\le\prod_i\cosh^2(\omega_i/2)\), with both bridge and \(b\) using the same completion on their common unsupported exteriors. Combining,
\[
 d_{\rm TV}(\mathbb P_a,\mathbb P_b)
 \le \min\{ C_0s\Delta_{\rm src},\sqrt{C_0sD_a/2}\}
     +\tfrac12\sqrt{\prod_i\cosh^2(\omega_i/2)-1},
\]
omitting the entropy option when unavailable. The true exterior moves along each path, and the top contribution is \(O(\sqrt{\sum_i\omega_i^2})\) at small total squared budget. The remaining source term is entirely the original relative absolute-mark drift against one actual top measure. No ambient volume factor or converse claim about a stationary marginal is introduced.

## Rate-limiting literal zeros and same-start phase crossings

For the primitive actual ordered contraction (or any literal reader whose true mass derivative obeys \(|\partial_{\log m}J_m|\le P_m\)), take the original positive cofactor budget \(P_m=(R_m(f)+R_m(g))/2\), \(R_m(f)=\Re\langle f,A_m^{-1}f\rangle\), or the correctly summed actual budget for the chosen reader. Its same-field transport gives \(P_{ae^u}\le e^u P_a\) when \(u\ge0\), with no assumption about the phase of \(J\). Thus for \(b\ge a\), writing \(c_\delta=e^{\log(b/a)}-1\),
\[
 |J_b-J_a|\le c_\delta P_a,\qquad
 \Delta_{\rm src}\le c_\delta\frac{\nu_a P_a}{H_a}.
\]
For a full cofactor with additional mass-dependent terms, the indicated derivative budget must be audited for those terms separately.

The same-field sign flips (including arrival at zero) require \(0<|J_a|\le c_\delta P_a\) on the support of \(\mu_a\). Define \(\rho_a=P_a\nu_a/\nu_a P_a\) and the true conditional-size CDF \(Q_a(t)=\rho_a(0<|J_a|/P_a\le t)\), ignoring the \(P_a=0\) null support of \(\rho_a\). Then
\[
 \mu_a({\rm sgn}J_a\ne{\rm sgn}J_b)
 \le c_\delta\,\frac{\nu_a P_a}{H_a}\,Q_a(c_\delta).
\]
This is the genuine rate-limiting source small-ball quantity: a physical \(Q_a(t)\lesssim t^\alpha\) on the original positive marked law would make same-field phase flips \(O(c_\delta^{1+\alpha}\nu_aP_a/H_a)\), stronger than its unsigned first-order amplitude budget. No such ambient small-ball exponent is assumed or established.

For a fixed finite jump from the common actual sign-conditioned start \(\lambda=\mu_a(\cdot\mid{\rm sgn}J_a=\pm1)\), take \(C_0=1/\mu_a({\rm sgn}J_a=\pm1)\). An opposite-final-sign event at the new mass is transported by the displayed path TV plus the same-field flip bound multiplied by \(C_0\) for the base final marginal; if the starting label is also changed, pay another \(C_0\) times the same bound. This describes a conditional finite-jump measurement with a shared physical anchor, not the true stationary \(b\) crossing rate under a different initial phase-conditioned law. The latter comparison, actual source drift ratio and quantitative nodal CDF remain the missing conditions.
