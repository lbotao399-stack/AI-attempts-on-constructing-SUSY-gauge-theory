# B08.5: true finite-floor partition is sandwiched by actual null capture and a finite amplitude slope

December 5, 2026. Use the original massless AP adjoint overlap \(D\), actual coisometry \(Q\), original nonnegative pivot \(p_A=p(D+\alpha Q^\dagger Q)\), and \(a=b\alpha\) in a fixed positive compact interval at \(b\asymp N\). For \(h>0\) fixed, let the compatible finite spectral floor raise the first \(k\) bare soft complex slots of \(|D|\) inside \(E_h\) by \(m_h=(h+a)/b\), with \(k\ge\min(\dim E_h,r_Q+2)\) and fixed upper bound \(r_Q+5\). It marks all original zero slots if there are that few; ties use complete charge/chirality-compatible packets. This is an estimating pressure only. Original Wilson/collar Haar gauge weighting is always retained and the true \(p_A\) stays unchanged.

## Real source-capture sandwich, no lower gap on nonzero bare modes

On the support of the finite-floor law, let \(d_0=\dim_{\mathbb C}\ker D\), \(U_0=Q|_{\ker D}\), \(R=U_0^\dagger U_0\), and let \(J_+\) be the number of nonzero filled Kramers pairs. If the true kernel is not fully captured, \(p_A=0\), and the capture factor below is zero. For full capture, let \(Q_\perp\) be the actual nonzero-space restriction of \(Q\) projected to the true orthogonal complement of \(\operatorname{ran}U_0\) in the retained coarse space. It is a coisometry on that complement because the original \(QQ^\dagger=I\) and the projected zero contribution is zero. The exact Jacobi identity in the original zero/high Schur factor gives
\[
 p_A = \alpha^{d_0/2} p_{D,\mathrm{nz}}\det(R)^{1/2}
 \left|\det\big[(1+\alpha)I_\perp+\alpha Q_\perp (D_{\mathrm{nz}}^{-1}-I)Q_\perp^\dagger\big]\right|^{1/2}.
\]
One way to obtain it is to choose an isometry onto \(\operatorname{ran}U_0\), write \(U_0\) as this isometry times \(R^{1/2}\), and use the principal-minor inverse identity to cancel the determinant on those captured rows. The compressed inverse \(D_{\mathrm{nz}}^{-1}-I\) is skew-Hermitian by the exact GW circle. This is not permission to replace any unselected angular response by a scalar in the weighted law.

On actual nonzero filled \(\sigma_i=\sigma_i(D)>0\), the finite positive bare floor multiplies the Kramers factor by
\[
 f_i=\sqrt{1+2m_h+(m_h/\sigma_i)^2},
\]
since the true normal GW identity gives \(|D+m|^2=(1+2m)|D|^2+m^2\) on any filled invariant slot. Counting each Kramers pair once,
\[
 p_{\rm floor}=m_h^{d_0/2}p_{D,\mathrm{nz}}\prod_{i=1}^{J_+} f_i .
\]
Define the genuine capture volume
\(\Xi=(\alpha/m_h)^{d_0/2}\det(R)^{1/2}\in[0,1]\), with the empty determinant one, and set it zero on uncaptured or unsupported fields. In particular the determinant is the full geometric capture volume, not a minimum angle or probability of uniform strict capture.

The coarse complement determinant is at least one by skew-Hermiticity. For its upper bound, let the nonzero bare singulars \(\sigma_j(D)\) be ascending and count Kramers multiplicity once. The singulars of \(D_{\mathrm{nz}}^{-1}-I\) then descend as \(\sqrt{\sigma_j^{-2}-1}\). Singular contraction monotonicity for the genuine coisometry compression gives the same upper for every corresponding retained complementary index. Its determinant contribution at that index is at most
\(\sqrt{(1+\alpha)^2+\alpha^2(\sigma_j^{-2}-1)}
=\sqrt{1+2\alpha+(\alpha/\sigma_j)^2}\).
If the corresponding smallest nonzero slot is actually filled, this is at most \(f_j\) because \(m_h\ge\alpha\). If the floor has fewer nonzero slots than the retained complementary count \((r_Q-d_0)/2\), it is only because the true \(h\)-cluster was already exhausted, and every unfilled remaining singular is \(>h/b\); its factor is then bounded by a fixed \(C_h\). Extra actually filled slots beyond the comparison only enlarge the positive denominator. This proves on the actual supported original fields
\[
 \boxed{\quad \Xi\prod_{i=1}^{J_+} f_i^{-1}
       \ \le\ \frac{p_A}{p_{\rm floor}}\ \le C_h\,\Xi.\quad}
\]
The constants depend on \(h,a_\pm,r_Q\), not on a lower gap in \(D_{\rm nz}\), localization, or a no-topology hypothesis. If unraised exact bare zeros remain, the finite floor itself is zero and \(d_0>r_Q\) makes the true original body zero. The inequalities are then raw weighted inequalities after multiplying by \(p_{\rm floor}\), not assignments to an undefined quotient. If \(p_{\rm floor}>0\) but \(U_0\) fails capture, both sides of the displayed supported quotient are zero.

Consequently the actual normalized mean \(\mathbb E_{\rm floor}\Xi\) bounded below is **necessary** for bounded \(Z_{\rm floor}/Z_A\). In an actual chart with only the proved outgoing compact-kernel capture \(\|U_0\|\le C/N\), original body suppression against even this **finite** floor is \(O(N^{-d_0})\), irrespective of arbitrarily small other nonzero eigenvalues. No chart prevalence follows. Conversely a lower bound on the full left expectation suffices, without postulating a uniform angular gap at every configuration or a bare nonzero gap.

## Finite actual floor-amplitude derivative is a sufficient lower test

Keep the actual field-dependent spectral slot selector independent of the diagnostic amplitude \(m>0\), vary that scalar only, and evaluate at \(m=m_h\). The physical gauge law itself is not varied. At this value put
\[
 S=\sum_{i=1}^{J_+}\theta_i,\qquad
 \theta_i=\frac{m+m^2/\sigma_i^2}{1+2m+(m/\sigma_i)^2}.
\]
This is exactly \(m\partial_m\log p_{\rm floor}(m)-d_0/2\) for the genuine fixed-field estimating Pf, not a derivative of spectral selection. On exact common zero fields the floor Pf and its amplitude derivative both vanish; no inverse on the common zero is used. The elementary identity \(f_i^{-2}=1-\theta_i-m/f_i^2\ge1-\theta_i-m\), and multiplication of factors in \([0,1]\), give
\[
 \prod_i f_i^{-1}\ge 1-S-J_+m .
\]
The right side is allowed to be negative; the true product is nonnegative. With \(J_{\max}\le(r_Q+5)/2\) fixed, averaging the preceding true lower over the actual normalized \(p_{\rm floor}\) law yields
\[
 \frac{Z_A}{Z_{\rm floor}}
 \ge (\mathbb E_{\rm floor}\Xi)
      \big[1-\mathbb E_{\rm floor,\Xi} S-J_{\max}m_h\big]
\]
whenever the genuine capture-weighted normalizer is positive. Here \(\mathbb E_{\rm floor,\Xi}\) means the exact \(p_{\rm floor}\Xi\)-weighted original gauge mean. Equivalently its excess slope is the logarithmic derivative of the actual capture-marked estimating partition with \(\Xi\) held fixed, minus the actual same-law mean of \(d_0/2\). Every other source/contact and every hard amplitude stays as originally prescribed. Thus a fixed mean capture volume and actual capture-marked excess floor slope at most \(1-\delta\) are sufficient. This is a finite-amplitude positive pressure criterion, not proof that either inequality holds on the actual thermal law. The source of any claimed lower comparison is explicit; no independent angular law or frozen capture event may substitute for it.

This packet gives an actual necessary capture-volume supplier and a complementary derivative test. It proves no uniform finite-floor ratio or B08.5 closure by itself.
