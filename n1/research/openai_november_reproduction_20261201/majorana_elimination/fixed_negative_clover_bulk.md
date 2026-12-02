# The complete clovers at fixed negative mass, with the physical small pairs isolated

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14, [Issue 107][issue], input [34fc34ff][input]. The November massive-QCD [marked shear][qcd] retains the physical insertions; the November chiral [comparison rate][chiral] requires their actual normalization. Use the original $\beta=4\log N$, $g^2=4/\beta$, $N=3t$, and fixed $m=-d$, $0<d\le1/2592$. The two results below concern, respectively, the full folded Ward calculation at $t=N/3$ in absolute-vacuum units and physically normalized clover rows in each original Pfaffian-sign sector. They retain the temporal spin seam.

## Full folded Ward reading at the prescribed clock

Write $A=CD_m$, $p=\operatorname{Pf}A/\operatorname{Pf}C$, and $\mathscr C=pA^{-1}$ with its polynomial cofactor extension. Let $Z_{\rm abs}=\int e^{-\beta E}|p|\,dU$. For each of the two physical rows at separation at least $t-1$, use the [original finite-range split (1)–(2)][split], with operator norm bound $B=9$, $J=\lfloor(t-1)/2\rfloor$ and threshold $0<\Lambda<9$. Its residual multiplier is
$$
 r_J(x)=\frac{\mathsf T_J((81+\Lambda^2-2x)/(81-\Lambda^2))}
                   {\mathsf T_J((81+\Lambda^2)/(81-\Lambda^2))},
$$
where $\mathsf T_J$ is the Chebyshev polynomial. The removed inverse polynomial has range at most $2J-1<t-1$. The original two-row coefficient on these supports is exactly the contraction of $\mathscr C\,r_J(AA^\dagger)$. Keep only the spectral projection of $AA^\dagger$ on $[0,\Lambda^2]$ in this last expression. This keeps the residual multiplier and all saturated zero pairs.

On a singular pair above $\Lambda$ the modulus of the oriented complementary product is exactly $|p|/\sigma$ where $\sigma>\Lambda$ is its singular value. If $p=0$, that high-pair product is zero because the zero pair is in its complement. The common skew singular frame and Chebyshev inequality give the following fieldwise operator bound without integrating a cofactor norm:
$$
 \big\|\mathscr C\,r_J(AA^\dagger)\mathbf1_{AA^\dagger>\Lambda^2}\big\|
       \le |p|\,\frac{2}{\Lambda}e^{-2J\Lambda/9}.                       \tag{1}
$$
For the full projected spatial sums use the shared $N^{-3/2}$ row factors and the complete electric and magnetic leaves of [the original estimator](regular_reference_ward_moments.md). The two bare row norms are bounded uniformly, including at $t\pm1$. Consequently the error in each original, oriented one-history mean divided by $Z_{\rm abs}$ is at most $C\Lambda^{-1}e^{-2J\Lambda/9}$. All signs in the retained cofactor are the original ones.

For any fixed $q>0$ choose $\Lambda=36(q+4)\log N/N$ at sufficiently large $N$. Since $2J\ge N/4$, (1) gives an error smaller than $C_qN^{-q-2}$ per row. The full signed means in $Z_m$ units are bounded by the [thermal source estimates](physical_current_root_contact.md), and $0<Z_m/Z_{\rm abs}\le1$. Expanding each original two-by-two Ward determinant in its two **independent** integrated columns gives, with superscript “low” denoting exactly the preceding projected residual on both histories,
$$
 \frac{|P-P^{\rm low}|+|\widehat\delta-\widehat\delta^{\rm low}|}{Z_{\rm abs}^2}
 \le C_q N^{-q}.                                                         \tag{2}
$$
The numerator sign may be tested in these positive units. If its magnitude is smaller than every inverse power, (2) needs a correspondingly sharper one-sided error or a different relative comparison.

## Quadratic clover tails in either original sign sector

Write $\nu$ for the absolute Pfaffian probability, either its positive- or negative-sign conditional probability, or its conditional probability in a fixed admitted inertia sector. With $\mu$ the pure Wilson probability, the [absolute pressure](endpoint_pfaffian_pressure.md) and [sector pressure](fixed_sector_absolute_pressure.md) imply $H(\nu\mid\mu)/V\le C_d\beta^{-1/5}$ for all large $N$, where $H$ is relative entropy and $V=N^4$. Indeed $\mathbb E_\nu E/V\le C/\beta$ by the half-stiffness comparison. Apply the flat upper bound on $\mathbb E_\nu\log|p|$ and the lower bound on $\log(Z_m/Z_{\rm g})$. Conditioning subtracts at most $C_d V[\beta^{-1/4}(\log\beta)^{5/4}+\beta^{5/4}/N]$ from the log absolute partition.

For a fixed plaquette orientation write $y_p=\beta(1-\operatorname{tr}U_p/2)$. Taking one of its axes as time in the pure theory, the [Wilson temporal kernel, (4)][moment] gives $\mathbb E_\mu \exp(\tfrac12\sum_{p\in D}y_p)\le 2^{3|D|/2}$ for each subset $D$ in that orientation. Expand the product of $1+e^{-T/4}e^{y_p/2}$ over the $V$ plaquettes. It dominates $\exp(\tfrac14\sum_p y_p\mathbf1_{y_p>T})$. Entropy and translation invariance give, for every such face,
$$
 \mathbb E_\nu[y_p\mathbf1_{y_p>T}]\le C_d(e^{-T/4}+\beta^{-1/5}).       \tag{3}
$$
Thus the [two original clover–gluino matrices](quantitative_magnetic_ward_probe.md), each divided by the original $g$, admit untruncated quadratic tests. Denote the resulting matrices by $O_E,O_B$ for the three electric and three magnetic planes. Their squared norms are bounded by a fixed constant times the sum of $y_p$ on their native leaves. On a union where one clover is large, the product of any two clover norms is bounded by the sum of their large squared norms, using the larger of the two. The tail of a fixed sum of nonnegative face defects is bounded by its number of terms times the sum of defects above the corresponding threshold. These facts apply also to clovers at different sites.

## All modes above a shrinking neighborhood of zero

Let $H=\gamma_5D_m$. Choose $r=\beta^{-1/100}$ and a real smooth odd function $f_r$ which vanishes on $|\lambda|\le r$, equals $1/\lambda$ for $|\lambda|\ge2r$, and has derivatives bounded by $C_j r^{-j-1}$ on $[-9,9]$. Such a function is obtained by multiplying $1/\lambda$ by a fixed smooth even cutoff of $\lambda/r$. The retained Wilson covariance is $f_r(H)\gamma_5$, with right factor $C^{-1}$ for Majorana rows. At a physical zero the omitted cofactor is defined by subtracting $p f_r(H)\gamma_5 C^{-1}$ from the undivided native coefficient.

There is a sitewise gauge frame in which, on $E\le C_0V/\beta$,
$$
 V^{-1}\|H'-H_{\rm flat}\|_{\rm HS}^2\le C(l^{-1}+l^2 E/V)\le C\beta^{-1/3},
 \qquad l=\lfloor\beta^{1/3}\rfloor .
$$
Use the translated [box tree construction, (1)](endpoint_pfaffian_pressure.md). Boundary hops contribute $CV/l$ to the squared Hilbert–Schmidt norm. On each internal hop square the sum of at most $Cl$ adjoint chords and average the translation of the boxes to bound the total by $Cl^2E$. Choose a minimizing translation; equivalently average the later estimates over all translations, using Jensen for the square root. The flat operator retains the seam. For every flat eigenvalue $\mu$ one has $|\mu|\ge d$. On $[-9,9]$ one has $|f_r(\lambda)-1/\mu|\le C_d|\lambda-\mu|/r$ for large $N$: for $|\lambda|\ge2r$ use the reciprocal identity, while $|\lambda|<2r$ gives $|\lambda-\mu|\ge d/2$. Taking squared matrix entries in the two Hermitian eigenbases and applying trace Cauchy–Schwarz yields
$$
 V^{-1}\|f_r(H')-H_{\rm flat}^{-1}\|_1\le C_d\beta^{-1/6}/r.             \tag{4}
$$
For each displacement the sum over roots of the trace norms of its selected blocks is at most the full trace norm. This bound applies at every displacement simultaneously.

After inserting two clover rows, truncate their squared norms at $C T$ with $T=K\log\beta$ and fixed sufficiently large $K$. The projected block error in the averaged reading, compared with the flat covariance in this frame and exactly the same clovers, is at most
$$
 C_d\left[T\beta^{-1/6}/r+
             (e^{-T/4}+\beta^{-1/5})/r+\beta r^{-1}e^{-cV}\right].        \tag{5}
$$
Here the threshold constant in $CT$ includes all leaf counts. The omitted field event has exponentially small probability under each stated law by the sector energy bound, and bare plaquettes are bounded. The frame may be averaged over translated boxes throughout: (4) follows in this average from its squared estimate, so no selection of a frame biased toward a particular source is required.

At each fixed displacement the flat kernel in the chosen box frame can be compared to the same free matrix with a prescribed native path joining the source sites. A fixed fraction $O((1+|z|)/l)$ of roots can meet a box boundary. For the others, telescope the fixed path in the tree frame and use Cauchy–Schwarz on the translated plaquette chords as in the tree estimate. The averaged discrepancy for the path is $O_z(l\sqrt{\mathbb E_\nu E/V}+l^{-1})$ before multiplication by $CT$. Equation (3) controls the omitted clover tails. Transporting the two clovers to one root now permits the [joint sector Maxwell law](fixed_sector_absolute_pressure.md) for fixed bounded tests. Truncate at a fixed height for this weak limit, then send the height to infinity using (3). Thus the entire retained covariance, with both unbounded physical clover rows, has at each fixed offset the flat massive Wilson propagator times the Maxwell two-clover contraction with its native spin matrices in order.

The same result holds for the **full spatial sum at any fixed disjoint clock**. Up to spatial radius $\beta^{1/32}$, sum (5) over at most $C\beta^{3/32}$ displacements; its error tends to zero. The flat massive propagator is exponentially summable in the spatial directions, uniformly in the period by distance conjugation and its gap $d$. Uniform clover second moments follow from (3), so the tails of its comparison sum vanish as a fixed inner radius tends to infinity, irrespective of frame. For the physical filtered covariance expand $f_r(9\cos u)$ in its even periodic cosine series. Integrating by parts $j+1$ times bounds the remainder after degree $D-1$ in supremum norm by $C_j r^{-j-2}D^{-j}$. Its polynomial in $H/9$ has range below $D$, so blocks at distance $D$ satisfy this same bound. Summing the physical tail beyond $\beta^{1/32}$ costs $C_j r^{-j-2}\beta^{(3-j)/32}$, which tends to zero for $j=12$. This argument keeps the original spatial normalization and either sign sector. At the growing clocks $t,t\pm1$ the collective block of the same polynomial vanishes between the whole time slices. The smooth filtered contribution there is smaller than every inverse power of $N$ in absolute physical units by increasing $j$. The sharper near-zero threshold in (2) uses the Chebyshev residual instead.

## The actual mass shell in the untruncated clovers

For $\beta^{-1/16}\le w\to0$, retain $d^2\le H^2\le d^2+w$. At fixed temporal offset $R$ the two-clover response in this shell, divided by $w^2$, equals in the limit the Maxwell clover contraction times $1/[32\pi^2m(1+m)^2]$ in each of the two actual Pfaffian-sign sectors. To see that the untruncated rows are admitted here, put $\eta=\beta^{-1/12}$. For either signed shell interval $I$, let $Q_I,Q_I^0$ be the corresponding interacting and flat projections in the tree frame. Comparing the two eigenbases gives
$$
 \|Q_I-Q_I^0\|_{\rm HS}^2
 \le \#\{\mu\ {\rm flat}:\mathrm{dist}(\mu,\partial I)\le\eta\}
           +\eta^{-2}\|H'-H_{\rm flat}\|_{\rm HS}^2 .
$$
Indeed the squared overlaps of eigenvectors with different indicator values sum to the left side. Outside the flat boundary layer each mismatch costs at least $\eta^2$ in the squared matrix difference. The flat boundary count is at most $C_d V(w+\eta)\eta$. Near the minimum the flat squared energy increases radially with derivative comparable to $|p|$, uniformly in direction. Thus its four-dimensional annular volume in a width $C_d\eta$ of squared energy is at most $C_d(w+\eta)\eta$. Enlarging the interval by $C/N$ covers each momentum grid cell. The same bound covers the lower endpoint at $d$. Both ranks are $O(Vw^2)$ by the [edge count](wilson_spectral_edge_count.md), so the trace-norm error divided by $Vw^2$ is at most $C_d\beta^{-1/96}$ on good energy fields, in mean over tree frames. This uses $\eta/w\le\beta^{-1/48}$ and $\beta^{-1/3}\eta^{-2}w^{-2}\le\beta^{-1/24}$.

Replacing $H^{-1}$ on either shell by the corresponding sign times $1/d$ costs $O_d(w)$ times its rank in trace norm. Use the squared-clover cutoff $CT$ with $T=K\log(1/w)$ here. Both $T(\beta^{-1/96}+w)$ and $(e^{-T/4}+\beta^{-1/5})/w^2$ tend to zero. The fixed path error in the preceding tree comparison is multiplied by $T$ after normalization. The [flat shell kernel](wilson_spectral_edge_count.md) at fixed offset tends after division by $w^2$ to $I_{12}/[32\pi^2m(1+m)^2]$ for the Wilson covariance. The native barred two-gamma rows satisfy $C^{-1}(\gamma_\mu\gamma_\nu)^T C=(\gamma_\mu\gamma_\nu)^\dagger$ for $\mu\ne\nu$. Thus the stated signed coefficient uses the prescribed ordered rows.

More explicitly let $q_i=2\sin(k_i/2)$ and $A=\sum_{i=1,2,3\ {\rm spatial\ axes}}q_i^2$. Define $\omega$ by $2\cosh\omega=2+A$. At a fixed integer $R\ge2$ the single-color same-plane Maxwell covariances for one magnetic plane $ij$ and one electric plane $0i$ are
$$
 \begin{aligned}
 C_B(R)&=\int \cos^2(k_i/2)\cos^2(k_j/2)(q_i^2+q_j^2)
              \frac{e^{-R\omega}}{2\sinh\omega}\frac{d^3k}{(2\pi)^3}>0,\\
 C_E(R)&=-\int \cos^2(k_i/2)(A-q_i^2)\frac{1+\cosh\omega}{2}
              \frac{e^{-R\omega}}{2\sinh\omega}\frac{d^3k}{(2\pi)^3}<0 .
 \end{aligned}                                                           \tag{6}
$$
The integrals are over the spatial Brillouin zone. Indeed the original four-leaf multipliers are $\cos(k_\mu/2)\cos(k_\nu/2)$. In plane $0i$ the two-cochain projection is $1-(A-q_i^2)/(A+q_0^2)$. The constant term times $\cos^2(k_0/2)$ has no Fourier coefficient at $R\ge2$. Different planes have zero covariance at this offset by spatial reflections. Summing the three planes and three colors gives the magnetic and electric shell limits $9 C_B(R)I_4/[32\pi^2m(1+m)^2]$ and $9 C_E(R)I_4/[32\pi^2m(1+m)^2]$. The clovers here already include $g^{-1}$ on each row. The two signs are strictly negative and strictly positive, respectively. These are the separated local shell readings at fixed $R$; (2) concerns the much smaller eigenvalues at the prescribed physical time. Its low cofactor has yet to be bounded on one side.

## Full scalar mass response in the original signed vacuum

For comparison the scalar bare mass derivative itself can be read without conditioning on the Pfaffian sign. Define $f_N(m)=V^{-1}\log(Z_m/Z_{\rm g})$ and let $\omega(p)=\sum_{\mu\ \mathrm{axes}}(1-\cos p_\mu)$ in this paragraph. The [uniform signed pressure][pressure] and its flat thermal trace comparison give $|f_N(m)-V^{-1}\log p_m(I)|\le C_d(\beta^{-1/5}+N^{-1})$ also in a fixed neighborhood of $-d$ inside $(-1,0)$. The [transfer curvature estimate][scalar] applies there to the scalar variation $m\mapsto m+u$: the positive one-particle middle block changes by $uI$, the pairing factors are fixed, and its smallest eigenvalue stays above $1/2$. In the complementary exterior-power representation, the exponential tangent to this block has convex traced log pressure, while the additive tangent loses at most $6N^3\|B^{-1}\|^2$ per slice in second derivative. Thus $f_N''\ge-24$. The letter $B$ here denotes that one-particle middle block. The flat normalized log has uniformly bounded second derivative on the neighborhood by the fixed flat singular gap. Taking the two supporting secants at length $(\beta^{-1/5}+N^{-1})^{1/2}$ therefore proves
$$
 \frac{1}{V}\partial_m\log Z_m
 = \frac{6}{V}\sum_{p\ \mathrm{thermal\ momenta}}
       \frac{m+\omega(p)}{\sigma_m(p)^2}
       +O_d(\beta^{-1/10}+N^{-1/2}) .                                    \tag{7}
$$
Here $\sigma_m(p)^2=(m+\omega(p))^2+\sum_\mu\sin^2p_\mu$ and there are six Majorana pairs per momentum. The original derivative is the integrated oriented mass cofactor; (7) includes every physical eigenvalue and all sign cancellations.

At $m=-d$ its limit exceeds $1/4$. For $\omega(p)\ge2d$ the Wilson bound $D_0^\dagger D_0\preceq8W$ yields $\sigma_{-d}(p)^2\le(8-2d)\omega(p)+d^2\le16(\omega(p)-d)$. Everywhere $\sigma_{-d}\ge d$, so the remaining integrand is at least $-1/d$. In continuum momentum counting the fraction with $\omega(p)<2d$ is at most $\pi^2d^2/32$ using $\omega(p)\ge2|p|^2/\pi^2$. The grid sum converges since $d>0$, and its limiting value is at least $6[1/16-(1/d+1/16)\pi^2d^2/32]>1/4$. This is the full scalar gluino mass insertion. The sign of the two-clover Ward numerator is a separate matrix-element question.

[Exact replay](check_fixed_negative_clover_bulk.py). Distinct OpenAI Codex AI review and contributions by `transfer_review` on the high-pair vacuum factor, spectral perturbation, untruncated tails, native barred rows and electric Fourier sign.

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/34fc34ff52a87cc1167109fe04b976ed222040a9
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L50-L77
[split]: ../continuum/x3_chebyshev_source_delocalization_gate.md
[moment]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md#L31-L56
[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure_review.md
[scalar]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_spatial_gluino_bilinear.md#L29-L36
