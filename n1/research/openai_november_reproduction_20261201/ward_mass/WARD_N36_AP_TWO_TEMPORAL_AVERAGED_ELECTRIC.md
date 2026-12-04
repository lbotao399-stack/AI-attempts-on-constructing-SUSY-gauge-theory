# N36 physical electric clover: independent latitude average with the signed vacuum

Keep the full off-column clover sums and spin projections of WARD_N36_TWO_TEMPORAL_ELECTRIC_DIPOLE.md. The same temporal links \(A:35\to0,\ B:11\to12\) lie at \(\boldsymbol 0\); use their fundamental angles \(\epsilon_A,\epsilon_B\), but independently average the axes \(n_A,n_B\) at fixed angles, rather than freezing orthogonal axes. All exterior links are fixed flat. The two varying links share no Wilson plaquette, so at these radii their actual conditional Wilson weights are constant over the product of latitudes. Normalize the raw real oriented Pfaffian by its flat value.

Put \(z=n_A\cdot n_B\). The full signed \(\epsilon_A^2\epsilon_B^2\) coefficient for each supported clock and spin is
\[
 \frac23\mathcal L_\sigma(h_L,h_R)+\frac13 V_{AB}\,g_\sigma(h_L-h_R).
\]
Here \(\mathcal L_\sigma\) is the ordered inverse/clover coefficient already measured for orthogonal axes. Extending it to arbitrary axes multiplies it by \(1-z^2\); the reverse route remains exactly zero. \(g_\sigma(h)z\) is the full bare clover bilinear after removing the explicit leaf sines. The first derivatives of the vacuum vanish by color trace. The mixed derivative of the normalized vacuum is \(V_{AB}z\) with
\[
 V_{AB}=\operatorname{tr}_{\rm spin,ends}(G D'_A G D'_B)
 = -8\big[d_+(11)d_+(23)+d_-(-23)d_-(-11)\big].
\]
In the trace notation \(D'_A,D'_B\) mean the **spin-site** variations only, including the factor two from the adjoint rotation and opposite AP/interior seam signs. The trace coefficient follows from \(-\operatorname{Tr}(GW'_AGW'_B)/2\) and \(\operatorname{tr}L_A L_B=-2z\) in the Pfaffian log. One must add this vacuum coefficient times the bare pin before averaging. Independent axis averaging then uses \(\langle z^2\rangle=1/3\).

To compute \(g_\sigma(h)\), introduce \(L(\mathbf p)=\sum_i\sin p_i\gamma_i\). The two endpoint clover rows contribute the momentum matrices \(2i\gamma_0 L(\mathbf p)/4\) and its adjoint. Thus conjugation by the normalized \(\gamma_0 L\) reverses \(\gamma_0\) in \(G\); all odd spatial sine terms integrate to zero. If \(A_w(h),B_w(h)\) are the scalar and temporal coefficients in the native AP \(G\) Fourier sum, each weighted by \(w=\sum_i\sin^2 p_i/3\), the trace with \(P_\sigma\) gives
\[
 g_\sigma(h)=\tfrac32[A_w(h)-\sigma B_w(h)].
\]
This is the same two-sided full electric source, not the coincident coordinate pin. In the lifted clock convention \(h_R=-1\), time translation of the flat AP reference gives the indicated \(h_L-h_R\) with the same source rephasing as the nonflat inverse.

The outward arithmetic signs are retained on all four supported pairs. Raw coefficients before \(36^{-3}\) are:

| Sink, source | \(+\) | \(-\) |
|---|---:|---:|
| \(11,0\) | \(9.08744113549173\,10^{-18}\) | \(-5.31861542719444\,10^{-18}\) |
| \(12,0\) | \(3.71277985581722\,10^{-18}\) | \(-2.03049174086848\,10^{-18}\) |
| \(11,-1\) | \(3.71277985581722\,10^{-18}\) | \(-2.03049174086848\,10^{-18}\) |
| \(12,-1\) | \(1.52800312229141\,10^{-18}\) | \(-7.84806237965284\,10^{-19}\) |

At \(12,0\) the vacuum contribution alone in the plus slot is \(2.65290806459723\,10^{-18}\), larger than its open contribution \(1.05987179121998\,10^{-18}\); in the minus slot it is \(-1.65304735881227\,10^{-18}\) vs \(-3.77444382056208\,10^{-19}\). This is a comparison of two terms of the same exact color-angle Taylor coefficient, not a phase-quenched calculation.

For fixed real axes the full finite-rank Pfaffian times divided reading is analytic on each complex angle disk of radius \(r=1/128\). Indeed \(\|G_0\|\le2\), \(\|\exp(2zL_n)-I\|\le e^{2|z|}-1\), and the two variations give \(\|G_0\Delta D\|<1/8\) there. Relative determinant bounds use rank at most 48, the original Pfaffian sheet, and the actual bounded leaf maps. The raw analytic read has a common bound \(M<2^{32}\) there (even the product of the two mode-rank determinant bounds, inverse norm 4, and determinant-free source row norms \(<1\) is below this). Independent axis inversion makes the average even in each angle; the explicit marks make it vanish if either angle is zero. Cauchy bounds the higher equal-angle remainder by \(8 M r^{-6}|\epsilon|^6\) for \(|\epsilon|/r\le1/2\), so at the real finite angle \(\epsilon=10^{-24}\) all eight signs persist even after positive conditional vacuum normalization.

All magnetic leaves remain zero; \(S_0=-T_0\) and \(P=0\) exactly on this family. No inference about the exterior gauge average or the full Ward endpoint sign follows.
