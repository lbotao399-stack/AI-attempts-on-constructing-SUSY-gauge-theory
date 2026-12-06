# B02 near-cut profile nulls with two actual Haar cuts

Use the canonical capped spatial \(2^3\), even temporal extent \(T=2m\ge24\), literal AP overlap and original four-slot ordered dual-top probe of B02_NATIVE_INTERIOR_NULL_SECOND_THERMAL_READER_0712.md. Consider half profiles having flat spatial data in the nominated tree gauge on the two positive cut endpoint slices \(1,m\). The reflected negative endpoints are flat as well. They need not agree at any other slice near either cut. Keep a common flat endpoint on at least one internal sheet outside the radius-four neighborhoods of **both** cuts. The assertion applies with this common interior sheet even if every other interior shape/anchor law varies with the profile pair. With the same positive exact half-only scalars and common two-cut saddle factor as in the earlier notes, the order-\(\beta^{-1}\) interior-null form is identically zero.

## Leading unnormalized cuts and the exact reset

At a crossing sheet both endpoint profiles vanish. Its actual leading rooted action is \(\tfrac12\sum_e w_e |\xi_x-\xi_y|^2\), since the common adjoint frame cancels inside the norm. Accordingly the original **unnormalized** limiting cut measure is a common positive scalar times independent normalized Haar for its root and the actual centered rooted Gaussian for its shapes. Equivalently the zeroth primitive seam factor is a fixed signed adjoint matrix (or its transpose in the second cut). Its average is exactly zero. Nothing divides individual cut pairs by a normalized heat-kernel mass or multiplies by an auxiliary Pfaffian.

At the specified internal reset sheet one flat endpoint is sufficient: completing the rooted square leaves the transverse norm of the other endpoint, independent of \(R=\operatorname{Ad}h\), whether it appears directly or conjugated. Its true leading root is Haar and independent of all other sheets after integrating its shapes. This uses the original normalized **internal** sheet only; during the proof its root is not fixed to any holonomy.

## Local variation allowed at both cuts

At order two the exact ordered Pfaffian is primitive-only by the AP chirality and same-half time support argument in the previous calculation. The direct and first-first parts of its coefficient are cut-local and have the same expectation for every pair, because the cut profiles and frames agree. For the remaining part consider the primitive return on cut \(i\), with other zeroth primitive factor on cut \(j\). Every active tangent vertex of \(\mathcal R\) is supported in the radius-four interval of \(i\); neither cut \(j\) nor the reset can be in that interval. On the spatially constant sector the multiplier is scalar. On a hard spatial shell it is the actual analytic function of the weighted AP shift or its adjoint, with the hard Wilson scalar \(b=2,4,6\). As in the native cut-local expansion, gauge-conjugate the complementary arc by a time-site change equal to the identity on that interval. Every outside root then enters only through the single ordered complementary holonomy based at its boundary; all original native arc and AP signs remain in that holonomy. This statement also follows by summing the Laurent series: an end-to-end shift power within the interval is either local, or a local product times a power of the same full holonomy. Safe absolute convergence ensures the operation is valid before integration; no winding cutoff is used.

Condition on all other roots including the opposite crossing root \(h_j\), and all active local shapes. Integration over the genuine Haar reset makes the complementary holonomy Haar, irrespective of the fixed \(h_j\) and the rest of its actual history. Hence the averaged signed primitive return is independent of \(h_j\), although it may still depend on profile-specific data arbitrarily close to cut \(i\). In the ordered product it is contracted only with the opposite zeroth factor, whose Haar mean is zero. Therefore this primitive term has zero expectation **separately for every pair**. The scalar \(Y^\dagger Y\) term and any local functions of the neighboring sheets satisfy the same conclusion directly, since they never see cut \(j\). No relation between the internal anchor laws of different pairs has been assumed. Applying it to both cuts leaves only the common cut-local coefficient, which vanishes in the null form \(\sum_{ab}\bar c_a K_{ab}c_b\) when \(\sum_a c_a=0\).

For an explicit genuine family use \(T=24\). Profile A is identically flat. In profile B take a nonzero fixed Lie element on an actual non-tree direction-1 spatial link on the positive slices \(2\) and \(11\), with every other spatial entry zero; rotate by the actual small amplitude \(\varepsilon\). A neighboring spatial plaquette, containing just that directed link, has positive Wilson deficit for sufficiently small nonzero real \(\varepsilon\). Thus B is not gauge equivalent to A. The actual cut endpoints \(1,12\) remain flat, and the internal sheet from time 6 to 7 has two flat endpoints and is outside both radius-four intervals. Profile B differs inside both such neighborhoods, so the earlier local-agreement hypothesis does not apply. Reflection supplies the genuine negative histories, and a collar follows from the original bounded-profile scale, not an artificial exterior test.

Consequently on the stated class the native reduced null is \(o(\beta^{-1})\) at each fixed canonical cutoff, and the prior \(T\)-uniform expansion gives \(O(\beta^{-3/2}\operatorname{polylog}\beta)\) for compatible bounded-profile families where the indicated separations hold. No finite-\(\beta\) sign, unrestricted inverse normalization, original B02 gate, or score follows. The exact arithmetic companion checks the noncommuting cyclic shift and reset algebra on finite quaternion fixtures; Haar conclusions follow from the preceding invariant-measure proof, not from substituting a finite group.


## Exact winding selector when the extra reset is absent

Still suppose that the opposite crossing sheet is flat at both endpoints and hence genuinely Haar at leading order. In a primitive return on the first cut, write its outside holonomy \(H=L R_{\mathrm{opp}}R\), with fixed products \(L,R\) once the remaining exterior anchors are conditioned. The zeroth opposite factor is a fixed linear functional of \(R_{\mathrm{opp}}\); after changing its Haar variable to \(H\), any such functional is of the form \(\operatorname{tr}(H^{T}B)\) with an actual transported matrix \(B\). This applies entrywise in the ordered contraction. A Laurent path between fixed local endpoints then requires only the following elementary Haar tensor, not evaluation of a new Gaussian:
\[
 {\cal U}_k(B):=\int_{SO(3)} H^k\operatorname{tr}(H^TB)\,dH
       =\lambda_k^{(0)} B_0+\lambda_k^{(a)} B_a+
          \lambda_k^{(s)} B_s ,
\]
where \(B_0=(\operatorname{tr}B)I/3\), \(B_a=(B-B^T)/2\), \(B_s=(B+B^T)/2-B_0\). For \(k\ge0\) the three coefficients are respectively
\[
 \begin{array}{c|ccc}
 k&\lambda^{(0)}&\lambda^{(a)}&\lambda^{(s)}\\ \hline
 0&0&0&0\\
 1&1/3&1/3&1/3\\
 2&-1/3&-1/6&1/6\\
 k\ge3&0&0&1/5
 \end{array}
\]
and for negative \(k\) only the antisymmetric coefficient changes sign. Transposed factors, AP signs and anchor paths belong to the actual \(B\) and Laurent coefficient; the table does not replace the full contraction by a scalar.

For proof, decompose a true rotation by its angle \(\theta\in[0,\pi]\) with density \((1-\cos\theta)/\pi\) and its uniform axis \(u\in S^2\). For \(c_k=\cos(k\theta)\), \(s_k=\sin(k\theta)\), and \(N_u v=u\times v\),
\(H^k=c_k I+(1-c_k)uu^T+s_kN_u\).
The elementary second and fourth axis moments give the coefficients
\[
 \tfrac13\mathbb E(1+2c_k)(1+2c_1),\qquad
 \tfrac23\mathbb E s_k s_1,\qquad
 \tfrac2{15}\mathbb E(1-c_k)(1-c_1),
\]
in the displayed order. Now \(\mathbb E c_0=1,\ \mathbb E c_{\pm1}=-1/2\), and all other integer cosine moments vanish. In particular all \(|k|\ge 3\) windings in this primitive-by-opposite-seam average use **only** the transported symmetric traceless sector. This does not imply a sign for those windings after the original matrix contraction.

Replay: 21,285 exact modular transport, circle/sector support and Haar-cosine projector checks. The group fixture checks the algebra, whereas the continuum Haar tensor and the original RP coefficient are established by the invariant-measure arguments above.
