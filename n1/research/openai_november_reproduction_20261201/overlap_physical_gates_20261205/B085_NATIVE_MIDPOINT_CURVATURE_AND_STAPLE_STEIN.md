# B08.5 native midpoint curvature and single-link Haar–Stein reduction

Use the actual gauge-integrated signed trace, same native plaquette collar and Wilson weight, same AP shifts, same source row and source/contact marks and original Z_A. Let w=p_A or raw D2. The source covectors below exclude w, which is restored on exactly the same histories at integration.

## All path differences are exactly odd midpoint curvature

If A and B are the two spin-independent adjoint transports with common based endpoints in a true nearest-neighbor shift commutator, write A=R B, R=Ad_P, where P=q0+q is the oriented fundamental plaquette quaternion in the output frame. For a degenerate commutator path the difference is zero. The paths differ by a contractible unit square, so their AP seam signs agree, are already included in A,B, and drop out of R. With [q]×v=q×v, the exact identity is
\[
 A-B=\frac{[q]_\times}{q_0}(A+B).
\]
Indeed, R−I=2q0[q]×+2[q]×² and (R−I)q0=[q]×(R+I), since [q]×³=−|q|²[q]× and q0²+|q|²=1. The strict native collar has q0≥c>0, so this is a uniformly smooth bounded coefficient there. If orientation reverses, swap A,B and use the same transported q with opposite sign; all subsequent spin factors and shift products remain in their original order. Expand the canonical four plaquette commutator terms including the adjoint channels by linearity. Unlike the old decomposition (R−I)B retaining only B, this identity expresses **the entire curvature contraction** as Σ_p q_p·A_p^mid with no discarded or separate quadratic piece. The old q-linear covector's change is O(|q|) per term relative to the same source, not an automatic gain on the combined divergence. For one term compare q0^-1(A+B) to 2q0 B using A−B=O(|q|) and 1−q0²=|q|².

The previous covariant Tikhonov Hodge formula may now be used on A^mid with zero separate even remainder. The true coclosed axial flux can still pair with this exact midpoint source; this identity does not average that flux away.

## Exact native conditional elimination of the one-link force-dependent part

At any fixed exterior of a directed link e, cyclically base or reverse each incident plaquette in the source frame of e so its positively oriented appearance is P_p=U_e B_p. Its scalar action term is unchanged. Rotate or negate the covector accordingly so the original q_p·A_p^mid is unchanged even when frame factors depend on e. These transformed covectors (write A_p) must be used with all their derivative contacts. For N≥3 each plaquette has four distinct boundary links, so sum incident formulas over all e and divide by four.

Write H=Σ_{p∋e} B_p=h S with h=|H|, S unit, k=# incident p. On an exterior permitting any admitted link, h≥kc because Σ q0p=Re(U_e H)≥kc there. Set V=U_e S=v0+v, and b_p=S^-1B_p=b0p+b_p^vec. Then Σ b_p=h is real, Σ b_p^vec=0, and the original conditional fundamental Wilson weight, ignoring only a constant independent of U_e, is exp(β h v0). Translated Haar is exactly Haar. Multiplication of quaternions gives
\[
 q_p=v_0 b_p^\mathrm{vec}+L_p v,\qquad
 L_p=b_{0p}I-[b_p^\mathrm{vec}]_\times.
\]
Let W_mark=C_col w, \(\bar A=k^{-1}\sum A_p\), and \(K(V)=\sum L_p^\mathsf T A_p(V)\). For left Haar tangent ∂_i in direction e_i, ∂_i v0=−v_i. Using its zero Haar divergence yields the **exact same-law identity**
\[
 \int e^{\beta h v_0} W_\mathrm{mark}\sum_{p\ni e}q_p\!\cdot\!A_p\,dV
 =
 \int e^{\beta h v_0}
 \left[
 W_\mathrm{mark} v_0\sum_{p\ni e} b_p^\mathrm{vec}\!\cdot\!(A_p-\bar A)
 +\frac1{\beta h}\sum_i\partial_i(W_\mathrm{mark}K_i)
 \right]dV.
\]
The conditional exterior Wilson factor is restored in both integrals, and both are integrated against the same original exterior Haar and divided by Z_A; there is no Markov-reference density ratio. Extend smoothly by zero where possible, or use weak derivatives with the corresponding collar boundary term. To differentiate through a spectral reader use smooth spectral regularization with controlled limit; include all derivatives of the original raw w, collar and contracted sources, 1/q0 and midpoint paths. A sharp spectral cutoff or collar does not grant automatic zero boundary terms. Exteriors permitting no collar support contribute zero when the weighted integrand is compactly supported or distributionally extended as specified. This signal can coexist with the global Hodge decomposition; it does not require inverting D*D or choosing a regulator parameter.

A useful true conditional bound follows without a thermal replacement. Since Σ|b_p−h/k|²=k−h²/k and \(\sum |b_p^\mathrm{vec}|²\le k-h²/k\le 2(k-h)\),
\[
 \left|v_0\sum b_p^\mathrm{vec}\!\cdot\!(A_p-\bar A)\right|
 \le \sqrt{2(k-h)}\big(\sum|A_p-\bar A|²\big)^{1/2},
 \qquad k-h\le \sum_{p\ni e}(1-q_{0p}).
\]
Thus for any original positive raw w, the remainder after averaging all links costs at most
\[
 \frac14
 \left[\sum_e\frac{\int Ww\,2(k_e-h_e)}{Z_A}\right]^{1/2}
 \left[\sum_e\frac{\int Ww\,\sum_{p\ni e}|A_{p,e}-\bar A_e|²}{Z_A}\right]^{1/2}.
\]
This is a same-history Cauchy bound, not an estimate proving that the right hand side is small. The first term uses exterior staple dispersion, no guessed Wilson Gibbs expectation under w; the second measures the actual imbalance of the adjacent source covectors, not bare gauge curvature. If the covectors happen to be identical around a link in its true source frame, the remainder there vanishes identically. In the genuine uniform-flux history of the preceding note, the force is zero and V=1, while b_p^vec=±sin θ e3 on the two incident 12 plaquettes. Opposite staple flux therefore pairs precisely with **differences** of actual adjacent source covectors, explaining why a bound on the force alone cannot control the full original trace.

This reduces the Ward supplier to a native marked divergence with explicit factor 1/(βh) and one signed exterior-staple/source-contrast estimate. It removes the separate even sector algebraically; neither a quantitative marked divergence, physical cofinal contrast bound, nor Ward score closure is claimed.

The explicit commuting flux pair (U^{+},U^{-}) obtained by reversing every subgroup angle cannot yield cancellation merely by sign reversal of the plaquette axis. A single constant quaternionic gauge rotation taking e3 to −e3 maps (U^+) to (U^-), so for any genuinely gauge-covariant marked reader the scalar contracted integrand has the same value at these two histories (and on gauge-conjugate neighborhoods). Both q and its exact midpoint source co-rotate; reflecting q while holding A fixed would change the native law of the marked contraction. This neither claims a nonzero actual contraction there nor rules out a different symmetry of the original contracted source.
