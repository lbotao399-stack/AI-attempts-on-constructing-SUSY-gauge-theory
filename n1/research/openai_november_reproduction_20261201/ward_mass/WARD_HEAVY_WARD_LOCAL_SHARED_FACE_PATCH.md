# Fixed late shared-face patches in the favorable heavy conditional

Use the [shared-face six-link Ward-local heavy conditional](WARD_HEAVY_WARD_LOCAL_SIX_LINK_ASYMPTOTIC.md) at \(m=-1/2\), \(\beta=4\log N\), with the source at zero and the center at \(t=N/3\). Keep its first four active links \((0,0,1),(t-1,0,1),(t,0,2),(t-2,2e_2,1)\). Replace the late pair at time \(t+2\) by the direction-two links based at any fixed nonempty finite \(\Lambda\subset\mathbb Z e_1+\mathbb Z e_3\). All links in this geometry are fully active; take \(N\) large enough to avoid aliasing the fixed patch. All late links appear in the original spatially summed electric reader at \(t+1\).

Write \(A_\Lambda\) for the undirected nearest-neighbor adjacency matrix on the chosen transverse sites and \(M_\Lambda=6I-A_\Lambda\). Then the leading late contribution to \(E_+(t+1)/\mathcal A_N\) is
\[
 8T_\Lambda,\qquad T_\Lambda=\mathbf1^\mathsf T M_\Lambda^{-1}\mathbf1,
\]
and the contribution to the minus row is zero. In particular, **any fixed patch with at most 709 late bonds** keeps both target signs for sufficiently large \(N\). This family has at most 713 fully integrated active links in the measured Ward stencils. The result is for fixed patches as \(N\to\infty\), with no claimed error uniform for growing supports or unrestricted Haar.

## Original face law and its tangent covariance

The exact conditional Wilson exponent on this late patch is
\[
 \beta\!\left[\sum_{x\in\Lambda}(6-\deg_\Lambda x)q_{x,0}
            +\sum_{\{x,y\}\in E_\Lambda} q_x\cdot q_y\right].
\]
Each nearest-neighbor pair shares exactly one plaquette, and all other faces touching a late bond have one late active link. No plaquette joins a late bond to one of the first four links. Degree is at most four, so every linear coefficient is positive and the unique maximum is the identity on the entire patch. The imaginary-vector Hessian at this maximum is \(M_\Lambda\) in each of three color directions. All its eigenvalues are at least two. Compact Laplace expansion gives the late second moments \(\beta^{-1}(M_\Lambda^{-1})_{xy}\) per color direction in leading order. This is the native shared-face precision, not an independent-site approximation. Full finite-Pfaffian coupling remains in the cubic source calculation and in its undivided smaller remainder by the same compact-support estimates as for the two-link case.

## Why the ordered coefficients do not depend on patch coordinates

For a specified late dressing site \(x\) and late pin site \(y\), use the same exact cubic coefficient as the six-link calculation; separate \(x\) and \(y\) in the two late local factors. All leading long factors except the one spatially differenced source leg are spatially constant. The differenced factor is either \(G_{Bs}^{(1)}\) (open term, depending on \(x\)) or \(G_{rs}^{(1)}\) (closed term, depending on \(y\)), and it occurs exactly once. Its leading spatial polynomial in the displacement \(z\) is \(-\tfrac34|z|^2 K_\sigma+2\sum_j z_j\gamma_j\). After summing source pins, the quadratic-in-translation terms proportional to \(|x|^2\) or \(|y|^2\) vanish because each source magnetic-plane profile sums to zero. The result is jointly affine in the independently shifted positions of dress and pin, and there is no mixed product of those translations: the open and sea contributions each have only the one differenced propagator. The local Wilson and electric pin blocks have identical orientation and relative endpoint positions under these translations.

At \(x=y=0\) the exact spin pair before division by 36 is \((48,0)\). The verified independent shifts \((x,y)=(e_1,0),(e_3,0),(0,e_1),(0,e_3)\) give the same result by Gaussian-integer trace arithmetic. By affineness this proves the ordered coefficient \((4/3,0)\) for all patch pairs. All 81 ordered pairs on a \(3\times3\) patch were also replayed explicitly. Relative to the old \(1/(6\beta)\) variance, the actual pair covariance weights are \(6(M_\Lambda^{-1})_{xy}\), which proves the formula \(8T_\Lambda\).

## Wedge and a connected finite fixture

With the old early shifted contribution retained, the centered electric pair in \(\mathcal A_N\) units becomes
\[
 u_+=\tfrac12(8T_\Lambda-8512/3),\qquad u_-=-2048/3,
\]
and \(b=(0,-512),c=(1024/3,512/3)\) are unchanged. Both strict signs follow whenever \(T_\Lambda<1064/3\) by the same exact wedges. Indeed \(P/\mathcal A_N^2\to1024u_+\) and \(\widehat\delta/\mathcal A_N^2\to-2[(1024/3)u_-+(512/3)u_+]\). The Neumann series \(M_\Lambda^{-1}=\frac16\sum_{n\ge0}(A_\Lambda/6)^n\) has nonnegative entries and row sums at most \(1/2\). Hence \(T_\Lambda\le|\Lambda|/2\), so \(|\Lambda|\le709\) is sufficient (and does not assert an optimal bound).

For a \(3\times3\) connected late patch, the corner, noncorner boundary and center entries of \(M_\Lambda^{-1}\mathbf1\) are \(23/84,9/28,8/21\), respectively, solving the three exact linear equations. Therefore \(T_\Lambda=58/21\), and
\[
 P_{\rm raw}/\mathcal A_N^2\longrightarrow-30269440/21,
 \qquad \widehat\delta_{\rm raw}/\mathcal A_N^2\longrightarrow+59629568/63 .
\]
The original signed conditional vacuum tends to one for fixed \(\Lambda\), by the unique pure Wilson maximum and bounded finite-rank coefficient polynomial, with the same reference sign. As in the smaller geometry, the interval in \(N\) is eventual and the fully integrated exterior is not addressed.

[Exact replay](verify_heavy_ward_local_shared_face_graph.py) verifies all the stated trace and wedge constants.

## An analytic sign-reversal control

There is no unconditional negative-sign conclusion even within the family of flat exteriors. For a connected \(\ell\times\ell\) square patch, \(\mathbf1^\mathsf T M_\Lambda\mathbf1=2\ell^2+4\ell\) by counting the two edge directions. By Cauchy–Schwarz in the positive form, \(T_\Lambda\ge\ell^4/(2\ell^2+4\ell)\). For \(\ell=28\) this gives \(5488/15\le T_\Lambda\le392\); hence \(224/5\le u_+\le448/3\). The original limiting \(P/\mathcal A_N^2=1024u_+\) is now strictly **positive**, while the same formula for \(\widehat\delta\) is still strictly positive because \(u_+<4096/3\). This is a shared-face, fully active, finite-patch comparison with the same physical clocks and the same signed AP fermionic cofactor. Only the selected set of active bonds changes. In particular it warns against replacing the actual exterior-weighted measure by a representative favorable flat conditional.
