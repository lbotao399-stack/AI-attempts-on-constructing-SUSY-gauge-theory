# The first nonzero mass displacement in a growing spatial Ward window

Use the [native temporal Ward rows][ward], with $\chi=\chi^E+\chi^B$, $T_0=\gamma_0\chi^E$, $S_0=\gamma_0(\chi^B-\chi^E)$. Use the physical antiperiodic time seam, $3\mid N$, $\beta=4\log N$, $g^2=4/\beta$ and the full signed local-Gauss vacuum. This calculation uses a growing time separation $R$ and identical real spatial weights at the two ends. Write $\delta_0=\beta^{-1/2}$. Take
$$
 R\to\infty,\quad R=o(\delta_0^{-1/11}),\quad
 u=R\delta_0^{1/11},\quad S=\lfloor\sqrt{R\delta_0^{-1/11}}\rfloor .
                                                                    \tag{1}
$$
Use a fixed nonzero, real smooth function supported inside the unit spatial cube, sampled at $\boldsymbol x/S$ and normalized to squared counting norm one. Hold this same weight and bare mass fixed at the three clocks $R-1,R,R+1$. Each of the three temporal source rows, the spin projections, and the order of the two gauge integrations in their determinants are exactly the ones in the original condition. For every fixed $M>0$ allow
$$
 -d_0(\beta)/2\le m\le M/R^4,\qquad |m|\le1/2592 .
$$
Here $d_0$ is the [native signed-window threshold][sign] with $d_0=O(1/\beta)$ on this trajectory. If $\mathfrak m_N$ denotes the quotient of these spatially weighted temporal readouts, then uniformly on this interval
$$
 R^4(\mathfrak m_N-m)\ \longrightarrow\ \frac{21}{2}.             \tag{2}
$$
In particular at zero bare mass this finite-spacing displacement is strictly positive at all sufficiently large cutoffs. The coefficient at unspecified growing clocks for the full spatial sum was computed in [the prior Ward-residue calculation][residue]. The present smooth-window estimate quantifies the clock and the interacting bare-mass response. We compute it using the [November QCD same-vacuum calibration and normalization][qcd], with a single physical Majorana species.

## Accuracy of the spatial sum at all three lags

The [rooted Hodge estimate](quantitative_magnetic_ward_probe.md) also controls all pairs of centered clover planes at an arbitrary separation $v$ in the origin's coordinate frame. For completeness, each normalized clover is a rooted average of four elementary faces with uniformly bounded base shifts. In its two-point function one may translate the second face base to zero and compare the new coordinate path with the prescribed common-root word. Their loop fills with at most $C(1+|v|)^2$ unit faces, so the error in expectation is at most $C\delta_0(1+|v|)^2$ by Hölder. In particular the same second-difference bound as equation (3) of the Hodge proof holds for the difference of the clover and flat clover covariances. Apply that kernel argument at a bounded shift of the origin for each elementary pair; its estimate on $D E(w)$ is still $C\delta_0(1+|w|)$, and all root changes have the indicated cost.

Inversion of all four coordinates preserves each signed centered clover as a two-form and takes the chosen coordinate word to the same ordered word from the origin to $-v$. The four-axis inversion has spin lift $\gamma_5$, preserving the charge form, Wilson action and spin seam up to the seam's change of representation. Thus every traced clover covariance is even in $v$, as is its flat value. Its constant error at $v=0$ is at most $C[\delta_0\log(2+\beta)]^{2/3}$ for equal planes by the single-plane estimate at bounded shifts. For different planes the covariance at the origin is exactly zero in each measure: reflection of a spatial axis in their symmetric difference flips just one plane. Such a reflection is spatial inversion composed with a proper lattice rotation and preserves the adjoint Majorana law. We obtain the entrywise bound
$$
 C\big\{[\delta_0\log(2+\beta)]^{2/3}
                 +(1+|v|)^2\delta_0\log(2+\beta)\big\}             \tag{3}
$$
for the full clover covariance discrepancy in the same frame. Simultaneous color rotation at the root gives the identity in the two open color components.

For spatial separation at most $CS$ and temporal separation $R+O(1)$ the [two-sided inverse estimate](growing_clock_gluino_sources.md) costs $C_p\delta_0$ for a fixed entry on the good set. Here on a dyadic shell of radius $j$ the bond chord bound is $C_p\delta_0(j+S+R)$. In the energy-norm estimate the additional $C_p\delta_0(S+R)\log(2+\beta)$ is bounded by $C_p\delta_0^{1/2}$ because $S\le C\delta_0^{-1/11}$ by (1). For the direct Born inner product use the coordinate tree rooted at the first insertion, with bond cost bounded by $C_p\delta_0(1+|z-x|)$ at a bond based at $z$, where $x$ is that insertion's site. The convergent convolution in the two-sided proof is unchanged.

On the negative side use the free massless column in this estimate, since $|m|\le d_0/2=O(1/\beta)$. On the nonnegative side take the free column at the same bare mass; the mass-error term then disappears. Uniformly down to zero, the free column and its fixed displacements obey the same $C(1+|z|)^{-3}$ bound. Indeed near momentum zero derivatives of order $j$ of the free inverse symbol are bounded by $C_j(|k|+m)^{-1-j}$; its Wilson square is bounded below by $c(|k|+m)^2$ there and uniformly positive away from zero. The usual dyadic Fourier estimate applies. The [entry and signed-minor bounds][sign] and the [plaquette exponential estimate][moments] cover this full mass interval. The negative side differs from the zero-mass leading expression $m$ in (2) by at most $C R^4/\beta=o(1)$ in scaled units.

Write $w_S(\boldsymbol v)$ for the overlap of the real normalized spatial profile with its translate by $\boldsymbol v$. It is supported at $|\boldsymbol v|\le CS$ and $|w_S|\le1$. The squared norm of the translated difference is $2(1-w_S)$ and is bounded by $C|\boldsymbol v|^2/S^2$ by telescoping unit differences. Write $d_v=1+R+|\boldsymbol v|$. The free massless Wilson column is $O(d_v^{-3})$ and its first differences are $O(d_v^{-4})$, also uniformly at positive mass by the symbol bound above. Its scalar component has the sharper noncoincident bound $C(d_v^{-6}+m d_v^{-2})$; a first difference gives one additional inverse power on both terms. In fact at zero mass, with $W=\sum_{\mu\ {\rm lattice\ axes}}(1-\cos k_\mu)$, the scalar symbol minus $1/2$ is
$$
 \frac{\sum_{\mu\ {\rm lattice\ axes}}(1-\cos k_\mu)^2-W^2}
 {2(\sum_{\mu\ {\rm lattice\ axes}}\sin^2 k_\mu+W^2)}.
$$
The subtracted constant is a contact and the remaining symbol has order two at zero. The change of this scalar symbol at $m\ge0$ has derivatives of order $j$ bounded by $C_j m |k|^{-2-j}$, integrating its mass derivative with denominator bounded below by $c(m+|k|)^2$. Dyadic Fourier bounds give the asserted estimates. In the negative comparison set $m=0$ in the free bounds.

In the signed trace, the inverse-entry error in either projection summed against $w_S$ costs $C(\delta_0+\beta\varepsilon)S^3=o(R^{-8})$ since $R^8\delta_0 S^3\le C u^{19/2}$. On the remaining free column each scalar spin projection of the two clover marks sees only the scalar gluino, since the other Clifford traces have odd length. Put $h=[\delta_0\log(2+\beta)]^{2/3}$ for the constant term of (3). The summed covariance errors in the vector and scalar projections, respectively, are bounded by
$$
 \begin{aligned}
 C\{h[1+\log(1+S/R)]+\delta_0\log(2+\beta)S^2\}&=o(R^{-5}),\\
 C\{h(R^{-3}+mS)+\delta_0\log(2+\beta)(R^{-1}+m S^3)\}&=o(R^{-8}).
 \end{aligned}                                                       \tag{4}
$$
These follow by summing (3) times $d_v^{-3}$ or $d_v^{-6}+m d_v^{-2}$ in three dimensions, using $R\le S\le C\delta_0^{-1/11}$, $m\le M/R^4$ in the free comparison. Both estimates hold at each neighboring time and spatial shift individually.

For the free infinite spatial sum the vector and scalar summands are bounded by $C d_v^{-7}$ and $C(d_v^{-10}+m d_v^{-6})$. Their first differences gain one inverse power from the differentiated Wilson or clover kernel. Applying $1-w_S\le C|\boldsymbol v|^2/S^2$ to these free **differences** gives biases bounded by $C R^{-3}/S^2=o(R^{-5})$ for the vector derivative and $C(R^{-6}+mR^{-2})/S^2=o(R^{-8})$ for the scalar derivative. The undifferentiated biases are $o(R^{-4})$ and $o(R^{-7})$ respectively. Consequently both original current derivatives and both full-pair readings have the accuracy needed below, before multiplying the independently integrated factors.

## The continuum and the first Wilson scalar in the spatial sum

We give spin-trace values divided by four and remove $g^2$ from both-field readings for this computation only. Restoring these common factors cancels exactly in (2). In the free infinite sum a transverse photon at $\boldsymbol k$ pairs with the gluino at $-\boldsymbol k$. Put $k=|\boldsymbol k|$ and $\boldsymbol n=\boldsymbol k/k$ off the origin. At separation $R>2$ the lattice photon and gluino poles have positive energies $E_g,E_f$; the two-line factor is $e^{-R(E_g+E_f)}$. The clover multiplies each curvature by the two centered cosines of its plane. At small momentum all these factors tend to one, including the temporal cosine at the Euclidean pole. Contact polynomials in the time Fourier variable are supported at bounded lag.

At the positive-time massless continuum pole take $\boldsymbol n$ along axis 3, with the two transverse potentials indexed by $i=1,2$. At the left vertex the electric field gives $-k$ and the $3i$ magnetic field gives $ik$ on that polarization; on the right the signs are reversed. The potential residue is $1/(2k)$ and the gluino residue at $-\boldsymbol k$ is $(\gamma_0+i\gamma_3)/2$. For the mixed electric-left, magnetic-right case the spin factor before the scalar denominators is $i(\gamma_0\gamma_i)(\gamma_0+i\gamma_3)(-\gamma_3\gamma_i)$. Its $\gamma_0$ trace divided by four is one; the other orientation gives the same value. The electric–electric and magnetic–magnetic projections also give one, since the temporal derivative and its gamma factor each reverse sign at the electric pair. Rotation gives this projection for every $\boldsymbol n$. Summing three colors and two transverse polarizations gives $3k/2$ before radial integration. In particular, with $b_0=9/(32\pi^2)$,
$$
 \frac32 \int_{\mathbb R^3} k e^{-2kR}\frac{d^3k}{(2\pi)^3}
 = b_0 R^{-4}.
$$
This is the common leading positive reflected reading of $EE,EB,BE,BB$, where $E,B$ label the electric and magnetic source here. Their spatially integrated leading spin Gram has equal entries. The axial point-local Gram has zero off-diagonal at the same leading order; its missing cross entry is recovered by the spatial sum.

For the first scalar spin trace the vector part of the gluino pole has an odd Clifford trace. Distinct planes also have zero scalar trace against a scalar gluino because $\operatorname{tr}(\gamma_\mu\gamma_\nu\gamma_\rho\gamma_\sigma)$ vanishes for distinct ordered planes. Thus the scalar parts of $EB,BE$ vanish in the entire free lattice sum. In the true Wilson pole let
$$
 b=1+m+\sum_{i\ {\rm spatial\ axes}}(1-\cos k_i),\qquad
 d=\sum_{i\ {\rm spatial\ axes}}\sin^2k_i,\qquad
 \cosh E_f=\tfrac12[b+(1+d)/b].
$$
Relative to its temporal gamma coefficient the scalar coefficient is
$$
 \frac{b-\cosh E_f}{\sinh E_f}
 =\frac{2m+m^2+2m(b-1-m)+(b-1-m)^2+
       \sum_{i\ {\rm spatial\ axes}}(1-\cos k_i)^2}{2b\sinh E_f}.   \tag{5}
$$
For the $BB$ scalar projection the two magnetic planes contract positively; the $EE$ scalar projection has the opposite leading sign because the electric Maxwell cross-time covariance is negative and there is no temporal gamma factor to reverse it. Let $mR^4\to\mu\in[0,M]$. At fixed $\boldsymbol y=R\boldsymbol k\ne0$, (5) times $R^3$ tends to
$$
 \frac{\mu}{|\boldsymbol y|}
 +\frac{|\boldsymbol y|^3}{8}
    \left(1+\sum_{i\ {\rm spatial\ axes}} n_i^4\right).
$$
The angular mean of the sum is $3/5$. At small momentum the scaled ratio is bounded by $C_M(1/|\boldsymbol y|+|\boldsymbol y|^3)$ from (5), $E_f\ge c k$ and $b\ge1$. Also $E_g\ge c k$, the photon field-strength residues are bounded by $Ck$ near zero, and the temporal gluino residue is $1/(2b)$. Outside any small ball both pole energies have a positive lower bound. These estimates justify dominated radial integration, also after taking the centered difference: the exact time multiplier there is $-\sinh(E_f+E_g)$, whose product with $R$ tends to $-2|\boldsymbol y|$. Use $\int_0^\infty x^j e^{-2x}\,dx=j!/2^{j+1}$. Relative to the common $b_0$ coefficient the $BB$ scalar at order $R^{-7}$ is $2\mu/3+3$. Its centered derivative at order $R^{-8}$ is $-2\mu-21$. The mass was held fixed in taking this difference. The $EE$ coefficients are their negatives. The massless negative-side comparison uses $\mu=0$.

## Temporal Ward quotient

In the [native projection order][ward] let $c_1,c_2$ be the scalar and temporal gamma traces for the full $\chi$ pair, and $\tau_1,\tau_2$ the centered temporal gamma and scalar traces of the mixed $\chi^E,\chi$ pair respectively. In the following array divide each reading by the common $4g^2$ of the original spin traces. Then (4)–(5) give
$$
 \begin{array}{c|c}
 \text{reading} & \text{scaled limit}\\ \hline
 R^4 c_2/(4g^2) &4b_0\\
 R^5\partial_0^c c_2/(4g^2)&-16 b_0\\
 R^5\tau_1/(4g^2)&-8 b_0\\
 R^7 c_1/(4g^2),\quad R^8\partial_0^c c_1/(4g^2)&0,\quad0\\
 R^8\tau_2/(4g^2)&(2\mu+21)b_0
 \end{array}
$$
The identity $S_0=\gamma_0(\chi-2\chi^E)$ reduces the original temporal numerator to $(\partial_0^c c_1)\tau_1-(\partial_0^c c_2)\tau_2$. Its denominator is $c_1\tau_2-c_2\tau_1$. Multiplying the numerator by $R^{13}/(4g^2)^2$ gives $(32\mu+336)b_0^2$; multiplying the denominator by $R^9/(4g^2)^2$ gives $32b_0^2>0$. Their ratio proves (2), including the uniform assertion by compact mass subsequences. For any fixed $\mu_1\ne\mu_2$ in $[0,M]$, the secant slope between bare masses $\mu_i/R^4$ consequently tends to one. The finite-volume undivided rows are polynomials in the bare mass. The uniform denominator lower bound therefore makes the quotient differentiable between the two masses, and the mean value theorem gives an intermediate bare mass at which its derivative tends to one.

The spatial profile in (1) has $S/N\to0$ and $S/R\to\infty$. The Ward change of variables with this profile also pairs each spatial-current divergence with it. This term can be retained. For each spatial $S_i$ or $T_i$ the correlation with the probe uses an odd Clifford word against an even one. The temporal gamma projection therefore selects the scalar gluino kernel and the scalar projection selects the vector kernel. Apply the same entry errors at each spatial shift and apply the smooth-profile bias bound directly to the centered spatial difference of the free kernel. Its full free spatial sum is zero by absolute summability and translation. Thus the additional terms in the temporal gamma trace are $o(g^2 R^{-8})$ and in the scalar trace $o(g^2 R^{-5})$. Inserting the complete divergences into both columns preserves (2). At disjoint time slices the source variation in the Ward identity vanishes. These are finite-width physical tests on the original action and signed normalization. The prescribed RC uses the entire spatial sum, separation $N/3$ and the lower search side in its common coupling family; its negative endpoint sign remains open.

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14 on [d993793d][input]. Distinct OpenAI Codex AI review and contributions by transfer_review to the spatial limit, Wilson coefficient, scalar kernel bound and the retained spatial divergence. [Exact spin, angular, radial and spatial-weight replay](check_spatial_window_ward_mass.py)

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/d993793d85c90125efca4588ffbfc87e6572c75d
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/signed/inputs/original_condition.md
[sign]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/sign.md
[moments]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/rooted_plaquette_reflection.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Core.lean#L55-L86

[residue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_microscopic_residue.md
