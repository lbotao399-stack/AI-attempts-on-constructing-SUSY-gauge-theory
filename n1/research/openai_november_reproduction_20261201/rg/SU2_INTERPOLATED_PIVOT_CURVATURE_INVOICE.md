# Summable interpolated fast curvature on the original history

Use the source-complete coordinate/averaged bridge, with the PR #268 coordinate pivot and the actual #157 ratio-three contact. This note distinguishes fast **spatially supported** curvature from the complete physical current-projected curvature.

## Uniform local estimate at actual fixed ratio

Take \(m\in[-1/25,m_+]\) for fixed finite \(m_+\), and put \(M_s=D_{EE}+s B_E^*c^{-1}B_E\) with \(0\le s\le1\). The original coordinate pivot has \(\Re D_{EE}\ge\lambda_3-1/25>1/600\) and the added contact is positive. Thus \(\Re M_s\ge\delta I\) with \(\delta=1/600\) for all compact gauge histories and all \(s\); \(\|M_s\|\) and its finite path range are uniformly bounded by \(K\) and \(r_*\), independent of finite periods. The oriented pivot determinant has a smooth real logarithm \(\Phi_s=\frac12\log\det M_s\). Parametrize marked link tangents as the original left rotations of the compact links (right and conjugate endpoint choices follow by conjugation). Write \(K_e=\partial_e M_s\), \(K_{ef}=\partial_{ef}M_s\); their supports are fixed-radius neighborhoods of the inserted marks, and \(K_{ef}=0\) for separated such neighborhoods.

Let \(G_s=M_s^{-1}\), \(C=B_E^*c^{-1}B_E\). Exact interpolation gives
\[
 \partial_s\Phi_s=\tfrac12{\rm Tr}(G_s C),\qquad
 \partial_e\partial_f\Phi_s=\tfrac12{\rm Tr}(G_s K_{ef}-G_s K_f G_s K_e).
\]
Insert \(\partial_sG_s=-G_s C G_s\), \(\partial_s K_e=C_e\), \(\partial_s K_{ef}=C_{ef}\) to get all four types of mixed curvature terms, including the \(C_{ef}\) and the two distinct contact-leg derivatives. No positivity of their signs is assumed. Exponential conjugation by \(e^{a d(\cdot,X)}\) for an arbitrary root set \(X\) changes any finite-stencil operator by at most \(K'(e^{a r_*}-1)\), where \(K'\) is an actual stencil row/column bound. Choose \(a>0\) with this \(\le\delta/2\). The actual resolvent between sets at distance \(d\) is then bounded by \(2\delta^{-1}e^{-ad}\) in operator norm. Mark-supported propagators in the above traces take distance cost on both oriented arcs. The unmarked \(C\) insertion has fixed-stencil range; summing its position in \(G_s C G_s\) preserves the same exponent up to a smaller fixed exponent (convolution of geometric sums). The root cardinality and matrix ranks are fixed. Consequently
\[
 \sup_{s,U,N}\sup_e\sum_f e^{a' d(e,f)}
        |\partial_e\partial_f\partial_s\Phi_s(U)|\ \le C_{\delta,r_*,K}
\]
for some \(a'>0\) independent of volume and history. The bound includes a uniformly summable row of marks on the actual compact gauge group, not just on a small-angle saddle. Replacing long resolvent powers by local box restrictions preserves the exponential tail by the connecting-resolvent identity. At either end of the interpolation the same-history averaged/coordinate factorization dictates the compensating contact, Schur terminal, and every shifted source. After untruncated saturation all \(s\)-derivatives cancel pointwise **before** the gauge integral, so this local estimate cannot be counted as a new physical nonzero curvature.

## The strictly spatial comparison can use the physical denominator

One identifiable subseries keeps only terms supported in a single time slice. To define it without invoking absolute convergence of raw Wilson paths, first drop temporal Wilson off-diagonal hops (keep the diagonal) and in \(B_E\) keep only those entries for which the fine site is at the coarse root's time. The latter exactly retains those contact shortest paths that use no temporal link. The resulting time-diagonal \(D_{EE}^{\rm sp}\) is a compression in that slice of the original principal Wilson operator; adding the spatial contact is positive. Apply the same gapped group-power calculus on each slice. At the level of each polynomial power this retains precisely the fully spatial terms, including the local contact derivatives. It is not legitimate to identify this with the whole unprojected interpolation. Its rooted curvature tails beyond degree \(R\) form a bounded multiplication \(F_R(U_\mathrm{sp})\) on the physical Hilbert space for any specified slice, with norm \(\le C e^{-a''R}\) per root.

At a physical cut away from the original current marks, this scalar gauge-invariant multiplication commutes with the canonical multiplication \(A\): in the \(T=A^{1/2}KA^{1/2}\) trace one cuts between its two multiplication halves. In the kinetically centered \(X\) trace use the same unitary polar change of basis as the original source transfer, so the represented operator is conjugate to multiplication and its norm still equals \(\|F_R\|_\infty\). One does not commute it through \(K\), or use an inverse kinetic factor. The true canonical transfer \(X\) at zero theta is positive; normalized physical trace is \(Z_N=\mathrm{Tr}_{\rm phys}X^N\). Write a separated marked history at this cut as a product of its two actual Hilbert–Schmidt amplitudes \(A,B\), with the original time powers and orientation. Its marked error is exactly \(\mathrm{Tr}(A^*F_R B)\), and
\[
 \frac{|\mathrm{Tr}(A^*F_R B)|}{Z_N}
   \le C e^{-a''R}\,\frac{\|A\|_2\|B\|_2}{Z_N}.
\]
This follows by Cauchy–Schwarz on the original canonical Hilbert space, not by using an absolute Pfaffian gauge measure. Keep all complete source summands and their signs when forming the two-component residual (one may triangle-bound these amplitudes for this *upper* estimate). If \(d\) is the original raw derivative column and \(W>0\) its actual raw Wronskian with \(c\), pairing with its independent unchanged history gives
\[
 \frac{|\det(\widehat{\mathcal R F_R^{\rm sp}},d)|}{W}
 \ \le\
 C e^{-a''R}\,\frac{\|d\|}{W}
     \left[\sum_{\ell\ {\rm original\ marks,\ roots,\ eligible\ cuts}}
                     \|A_\ell\|_2\|B_\ell\|_2\right].
\]
The root/cut sum must be paid; it is not an insertion at unrelated times or an average over unmarked histories. The positive scalar determinant contributes no new ratio to this exact physical transfer argument. This is a true estimate for the stated spatial component, expressed in original thermal amplitudes; a volume-uniform or subexponential compared-to-\(W\) bound for the norm ratio is still an independent physical-current estimate. Temporal or marked-cut collisions cannot be included without the original contact dictionary.

## Exact unpaid integral

Write \(H_R^{\rm time}\) for the sum of omitted fast-pivot curvature atoms with temporal support, and \(\mathcal Q_R^{\rm time}\) for the corresponding terminal/shifted-source errors under the chosen truncation. On the full same-history regulator the missing quantity is the single signed response
\[
 \frac{\det\!\left(
      \widehat{\mathcal R\,H_R^{\rm time}}
        +\widehat{\mathcal Q_R^{\rm time}},\ d\right)}{W},
\]
where the raw hatted integrals retain the physical Wilson action, full terminal signed Pfaffian and all original sources. A connected common scalar can be subtracted since \(\widehat{\mathcal R}=0\) for the original residual, not pointwise. Pointwise gap or positivity of \(M_s\)'s pivot Pfaffian gives no lower bound for \(W\) or for this signed mixed integral. Short-range curvature summability in \(e,f\) is therefore not yet a summable trajectory estimate for the physical response. No score criterion is assumed closed here.

There is an unconditional summable subestimate for the **bounded canonical source channels** (e.g. the magnetic clover channel, using the pinned original \(X^{1/2}U_{\rm mag}X^{1/2}\) factorization). Take \(N\) even and cut at the chosen empty time and the antipodal time, assigning half-steps symmetrically if a transfer mark borders the other cut. For both pieces the total positive powers of \(X\) are \(N/2\). Schatten Hölder, allocating exponent \(N/a_i\) to each factor \(X^{a_i}\), gives \(\|A\|_2/\sqrt{Z_N}\le\prod_{j\in A}\|U_j\|\), and the same for \(B\). For the original summands with bounded normalized kernels from dressed_thermal_mark_bound.md, each local clover/CAR coefficient is uniformly bounded on the bare cap, apart from the declared finite-degree \(\beta\) factors of its literal source. The finite number of source summands, spatial projections and curvature roots/cuts give only polynomial powers of \(N,\beta\). Hence on that stated subchannel the same-history \(\mathrm{Tr}_{\rm phys} X^N\)-normalized tail is \(O(N^{-p})\) for any fixed \(p\) by taking \(R\ge C_p\log N\), including \(\beta=4\log N\). This sharpened statement does not apply to unbounded electric endpoint derivatives without their additional Casimir estimates. It also does not divide by a normalized current signal that might be much smaller than \(Z_N\).
