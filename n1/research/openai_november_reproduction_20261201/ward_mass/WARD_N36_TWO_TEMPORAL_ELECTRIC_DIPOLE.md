# Actual N36 two-temporal-link electric dipoles: outward AP off-column evaluation

At \(N=36,m=-1/2\) keep AP fermions and periodic gauge links. Activate only the forward temporal links \(A:(35,\mathbf0)\to(0,\mathbf0)\) and \(B:(11,\mathbf0)\to(12,\mathbf0)\) with two orthogonal fundamental quaternion axes \(n_A,n_B\), each \(q_\nu=(\cos\epsilon_\nu,\sin\epsilon_\nu n_\nu)\). All other links are identity. The [one-seam oriented leaf table](WARD_N36_AP_SEAM_WARD_LEAF_NOGO.md) still applies separately to each link because their time supports are disjoint. On either endpoint time of link \(\nu\), the complete \(F_{0i}\) equals \(\sin\epsilon_\nu\,n_\nu(\delta_{e_i}-\delta_{-e_i})/4\). At the tail use only the future half, at the head only the past half; the origin cancels within each half. Gauge transport on each actual local leaf fixes its axis. Every \(F_{ij}=0\).

Use the ordered Dirac bilinear convention of [the original fixed-field clover projection](WARD_N36_LOCAL_MAGNETIC_CLOVER_OUTWARD.md): \(P_\sigma=(I+\sigma\gamma_0)/2\), \(\Gamma_i=\gamma_0\gamma_i\) on the reader, \(\Gamma_j^\dagger\) on the source. Sum over all spatial points on both slots, all three electric planes, and all four spin outputs before projecting by \(P_\sigma\). The standard optional common spatial factor is \(36^{-3}\). The following evaluates these explicitly gauge-invariant fixed-field clover bilinears; no claim that a single projected restricted row is a positive-transfer Gram or the full integrated determinant is made.

## Off-column blocks and the two genuine color bridges

Use the same \(\gamma_0=\big(\begin{smallmatrix}0&I\\I&0\end{smallmatrix}\big)\), \(\gamma_i=\big(\begin{smallmatrix}0&i\sigma_i\\-i\sigma_i&0\end{smallmatrix}\big)\) as the archived ordered AP fixture. Put \(d_\sigma(d)=A_d+\sigma B_d\) for the common-column block \(G(d,\mathbf0)=A_dI+B_d\gamma_0\). In the off-column dipole scalar and temporal spin terms are even in the spatial separation,
\[
 G(d,e_i)-G(d,-e_i)=2C(d)\gamma_i,\qquad
 C(d)=\frac1{3N^4}\sum_p\frac{\sum_{k=1}^3\sin^2p_k\cos(dp_0)}{(m+W(p))^2+\sum_{\mu=0}^3\sin^2p_\mu},
\]
with the genuine \(36^4\) AP Fourier mesh and \(W=\sum_\mu(1-\cos p_\mu)\). This follows by spatial parity and permutation symmetry in the \(\gamma_i\) sine numerator. It is a sum including both AP images, not an infinite-volume asymptotic. In our frame \(\Gamma_i\gamma_i=\gamma_0=\gamma_i\Gamma_i^\dagger\). Thus the full signed left and right spatial dipoles on a column through the active hops are \(+6C(d)\gamma_0\) and \(-6C(d)\gamma_0\) respectively, before their \(1/4\) each. The right minus is spatial displacement reversal.

In spin sector \(\sigma\), the derivative in \(\epsilon_\nu\) of the physical Wilson matrix is \(2s_\nu B_\nu\otimes L_\nu\), \(L_\nu v=n_\nu\times v\), \(s_A=-1,s_B=+1\), with
\[
 B_\nu=|r_\nu+1\rangle\langle r_\nu|\otimes P_+
       -|r_\nu\rangle\langle r_\nu+1|\otimes P_-,\qquad (r_A,r_B)=(35,11).
\]
For \(A\) interpret \(r_A+1=0\); the AP seam sign has already been included in \(s_A\). The two clover color vectors are orthogonal, so the free term is zero; the entire first inverse correction is zero **at any small angles**: \(\delta D_A\) kills its own axis on the source side and \(\delta D_B\) its own axis on the reader side. At quadratic order in the inverse perturbations only \(G\,\delta D_A\,G\,\delta D_B\,G\) survives: \(n_B^\mathsf T L_A L_B n_A=1\) while the reverse order and same-link terms vanish. Thus after both linear leaf factors the first coefficient is biquadratic in \(\epsilon_A,\epsilon_B\), and multiplying by the original real oriented vacuum Pfaffian relative to flat does not change it. The Pfaffian has relative orientation \(+1\) at zero angle and cannot cross zero on the small path used below.

For \(t_1=0,t_2=12\), the complete bilinear in this frame has the spin coefficient matrix
\[
 9 C(12)\{ C(11)d_+(23)P_+ + C(-23)d_-(-11)P_-\}
\]
multiplying \(\epsilon_A^2\epsilon_B^2\). Each projector has trace two. The overall \(+9\) includes the negative AP seam sign and the dipole source's negative skew spatial direction. Other supported times follow by picking the corresponding free lags:
\[
 \mathcal L_\sigma(t_2,t_1)
 =18\,C(t_2-a_L)d_\sigma(a_R-b_L)C(b_R-t_1),\qquad
 (a_L,a_R,b_L,b_R)=(0,35,12,11)\ {\rm or}\ (35,0,11,12)
\]
for plus/minus respectively. Boundary coefficients use actual folded coordinates; when representing source slice \(35\) as \(t_1=-1\), evaluate at \(35\) and multiply the full ordered read by \(-1\) from the AP source rephasing. This is not an AP sign on a plaquette.

## Directed evaluations at the actual time and volume

The following values approximate certified unnormalized projected coefficients \(\mathcal L_\sigma\) (multiply by \(36^{-3}\) for the normalized bilateral read if desired). Each enclosed sign has magnitude \(>10^{-19}\) in these units.

| Sink, source (relative lag) | \(+\) | \(-\) |
|---|---:|---:|
| \(11,0\) (11) | \(+3.93842930639772\,10^{-18}\) | \(-1.38668865230568\,10^{-18}\) |
| \(12,0\) (12) | \(+1.589807686829975\,10^{-18}\) | \(-5.661665730843128\,10^{-19}\) |
| \(11,-1\) (12) | \(+1.589807686829975\,10^{-18}\) | \(-5.661665730843128\,10^{-19}\) |
| \(12,-1\) (13) | \(+6.417503741905272\,10^{-19}\) | \(-2.311582978234208\,10^{-19}\) |

At fixed source \(0\) the lag 13 bilinear is exactly zero by curvature support. For the original fixed-origin pair, this distinguishes the genuine nonzero shifted read from an absent one on the same field; a different frozen source origin is not silently substituted.

One can make the sign hold on an actual finite field with small **equal** angles \(\epsilon\), not just as a formal coefficient. The flat heavy inverse obeys \(\|G\|\le2\), since \(m=-1/2\) gives free symbol squared \(1/4+W+(W^2-\sum_\mu (1-\cos p_\mu)^2)\ge1/4\). The norm of the entire two-link perturbation is at most \(4\epsilon\), and that of its difference from its linear approximation at most \(4\epsilon^2\), by integrating the rotation derivative twice. In the Neumann inverse the error in the quadratic term is at most \(256\epsilon^3\); the higher tail is bounded by \(2048\epsilon^3\) for \(\epsilon\le1/16\). Each exact leaf source row has operator norm \((\sqrt6/4)\sin\epsilon\), and the projector has trace two, so the unnormalized read is \(\sin^2\epsilon(\epsilon^2\mathcal L_\sigma+R_\sigma)\) with \(|R_\sigma|\le 5000\epsilon^3\). For \(\epsilon=10^{-24}\) the rigorous leading margin dominates. The flat-to-field Pfaffian interpolation stays nonsingular by the same Neumann condition and has its original positive orientation relative to flat. This is not a radius bound for any exterior Haar tube or an actual moderate-amplitude measurement.

## Which added support is needed to escape pure-electric Ward degeneracy?

All magnetic leaves vanish on this two-temporal-link family, so the native source identities \(T_0=\gamma_0\chi^E\), \(S_0=\gamma_0(\chi^B-\chi^E)\) give \(S_0=-T_0\). The original \(P=s_2\tau_1-s_1\tau_2\) therefore vanishes **exactly** on this restricted class, even when the electric coefficient above survives. No full Ward endpoint sign can be inferred.

A purely spatial link at time \(r\) can give magnetic curvature only at time \(r\). With fixed source at 0, adding one at \(r=12\) gives only central magnetic support, not source/reader magnetic support at either *centered derivative* lag 11 or 13. If deliberately averaging source origins on the frozen non-translation-invariant field, the support test must instead be applied to each paired origin; e.g. a magnetic mark at 12 can then pair with the electric origin at \(-1\) on lag 13. For the fixed-origin rows, placing one spatial active link at 11 or 13 can insert an \(EB\) term in a shifted read, but not a \(BB\) term. Moreover its naïve flat order-\(\epsilon_A\epsilon_{\rm sp}\) **full** E–B spin trace vanishes: the literal linear electric source from the temporal link has symbol \(\Gamma_E=\gamma_0 L\), \(L=\sum_i\sin p_i\,\gamma_i\) up to a scalar exponent. Multiplying the flat Dirac symbol numerator by \(\Gamma_E^\dagger\) gives a linear combination of \(\gamma_0 L,L,\gamma_0\), since \(L^2=|\sin\mathbf p|^2 I\). Its trace against any spatial bivector, with \(P_\sigma\), is zero termwise. This does not prohibit higher nonflat terms. To access a direct \(BB\) centered discriminator on this fixed-origin fixture, allow two additional spatial links with matching magnetic color contraction, at 0 and 11 or 13. That is the minimal magnetic time support, not by itself a proof of a nonzero full \(P\).

The companion Node verifier encloses the true AP Fourier blocks and all eight coefficients at scale \(10^{48}\) using exact integer interval arithmetic, and checks 24 exact Clifford/color identities. It evaluates no signed exterior Haar integral and awards no score.
