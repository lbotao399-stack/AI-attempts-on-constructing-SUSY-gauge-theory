# C15: exact scalar excess supported on chiral zero modes

Continue the same-Weyl ternary block of #408 with \(p\) real charge pairs, fine pullback projector \(P\), noise \(c_b=(1-b^{-1})/2>0\), and \(\tau=(bc_b)^{-1}\). Normalize the field scalar by the fixed Gaussian factor \(s_b^p\) as in the 12:12 packet. Write \(D\) for the fine massless operator, \(p_0=\mathrm{Pf}(CD)\) in the positive orientation, \(\Pi\) for its orthogonal kernel projector, \(h=\mathrm{rank}\,\Pi\), and \(p_\perp\) for the nonzero-complement Pfaffian (only its modulus enters below).

For \(0<m\le1/2\), on the ordinary one-Weyl retained range,
\[
 B_m=PD_m^{-1}P=P\Re(D_m^{-1})P
     =m^{-1}P\Pi P+P-P\Pi P+o_U(1)
\]
in operator norm at every fixed finite gauge field. The regular-complement limit uses the normalized overlap spectral relation \(\Re(\lambda^{-1})=1\); the \(o_U(1)\) is not asserted uniform. The exact oriented determinant ratio is
\[
 \frac{\mathrm{Pf}(C(D_m+\tau P))}{(1+\tau)^p}
     =\mathrm{Pf}(CD_m)\,
       \det\nolimits_{\mathrm{ran}P}
       [I+(\tau/(1+\tau))((m^{-1}-1)P\Pi P+o_U(1))]^{1/2}.
\]
Let \(R\) be a charge-compatible isometry onto the kernel. If \(h=0\), the limit is \(p_0\). If \(h>0\), use \(\mathrm{Pf}(CD_m)\sim m^{h/2}|p_\perp|\); only the \(\mathrm{rank}(P\Pi P)\) positive projected eigenvalues can contribute poles. Thus the **exact** fixed-field scalar in units of \(s_b^p\) equals, on a singular field,
\[
 |p_\perp|\,(b s_b)^{-h/2}\sqrt{\det(R^* P R)},
\]
with the determinant zero when the rank is below \(h\). The nonzero spectra of \(P\Pi P\) and \(R^*PR\) agree, and \(\tau/(1+\tau)=1/(bs_b)\). This proves both the Weyl support rule and the precise nonnegative orientation of this particular scalar trace; a gauge zero mode in the opposite chirality forces it to vanish. One must integrate this raw term with the original **pre-Pf** gauge weight. The massless vacuum law assigns weight zero to the support of that integral and cannot supply it by itself.

## Exact averaging over physical charge-pair coordinates

Fix \(M\) orthonormal pairs in the actual retained pullback frame on the same gauge fiber, measurable using the outer link/frame data. Form a subframe by an independent uniformly random subset \(S\) of \(q\) *whole* charge pairs. For \(h=2\ell>0\), on a fixed gauge history,
\[
 \mathbb E_S\sqrt{\det(R^*P_S R)}
 =\frac{\binom q\ell}{\binom M\ell}
   \sqrt{\det(R^*P_{\rm all}R)}
\]
for \(\ell\le M\) (zero when \(q<\ell\); if \(M<\ell\) all volumes vanish). An arbitrary real coordinate sample that splits charge pairs is not this statement.

Proof: in the original adjoint charge convention \(C\) is real with canonical block \(J\), and \(C\) composed with conjugation gives a charge antiunitary squaring to \(-1\); it preserves the massless kernel because \(D^T C=CD\) and \(D\) is normal. The real Weyl frame and each charge-pair projector intertwine it. In symplectic orthonormal frames let \(V\) be the \(2M\times 2\ell\) matrix of overlaps. For a pair projector the positive Gram matrix \(V^*P_S V\) is charge-compatible, so \(\sqrt{\det(V^*P_S V)}=|\mathrm{Pf}(V^T J_S V)|\), where \(J_S=P_S J\). The absolute can be fixed without cancellation: expand the pullback of the top wedge of the charge two-form. It is the sum of the \(2\ell\times2\ell\) complex minors \(V_I\) for full \(\ell\)-pair subsets \(I\subset S\), in the ordered pair convention. Every \(V_I\) intertwines the square-minus-one antiunitary, so \(\det V_I\ge0\): its nonreal eigenvalues occur in conjugate pairs and every real generalized eigenspace has even complex dimension. This remains true by continuity at singular minors. The same orientation also makes the positive Gram Pfaffian nonnegative. Every \(\ell\)-pair subset occurs with probability \(\binom q\ell/\binom M\ell\), which proves the formula. Equivalently, for nonuniform independent pair selection the coefficient of each positive minor is the probability all its pairs are selected.

The law conditional on the retained-link frame need not change when applying this identity; the only average introduced here is over an auxiliary choice of measured retained coordinates. The vacuum contribution is the same for every \(S\) in its own reference units. Consequently the averaged source-independent **excess** is precisely the singular-sector sum with the above factor \(\binom q{h/2}/\binom M{h/2}\). If contributing sectors have \(h\ge4\), this gives a factor at most \(q(q-1)/(M(M-1))\) for \(M\ge2\). The statement is an average over subframes, not an estimate for every predetermined spatial row or for the full field density. It also needs a bound on the raw excess of the full frame and does not prove a uniform scalar-pressure estimate. In particular trivial charge splitting or random averaging cannot close the actual extensive RG gate.

Two exact fixtures: orientation and quadratic determinant identities are checked in the native positive terminal fixture from 12:12; pair-sampling minors are checked in quaternionic intertwiners with both complex spin components active.

## Positive set expansion and exact degree selection

For a fixed gauge fiber with \(Z_0>0\), let \(F(S)\) be the conditional scalar in its own fixed Gaussian units. The preceding diagonal-pair expansion gives
\[
 F(S)=1+\sum_{\varnothing\ne I\subseteq S}\mathfrak t_I,\qquad
 \mathfrak t_I=
 \frac{1}{Z_0}\int_{h=2|I|}|p_\perp|\,(bs_b)^{-|I|}\det(V_I)\,d\mu_g\ \ge0 .
\]
The omitted zero-minor/opposite-Weyl histories contribute exactly zero; \(d\mu_g\) is the original conditional gauge law **before** multiplying by \(p_0\). Thus every finite difference in distinct added pairs is nonnegative, and the Möbius coefficient at \(I\) isolates exactly the dimension \(2|I|\) of the contributing radical, rather than combining all higher zero strata. For the native \(h\ge4\) singular stratum the singleton increments vanish. This precise decomposition reduces the source-free scalar-log upper bound to a positive local-index-weighted pressure problem, not to signs or cancellations. The log itself does not inherit the coefficient positivity automatically, and no uniform spatial locality of \(\mathfrak t_I\) is assumed.

Replay count: 13,568 exact modular comparisons for the paired-minor identity and sampling factors. Nonnegativity over the physical complex field uses the charge argument above, not finite-field ordering.
