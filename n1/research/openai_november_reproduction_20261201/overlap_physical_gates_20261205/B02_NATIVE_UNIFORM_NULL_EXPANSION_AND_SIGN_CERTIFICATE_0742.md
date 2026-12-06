# B02 native interior-null coefficient: uniform running-coupling reduction and rational sign certificate

Fix canonical capped \(2^3\times T\), even \(T\ge4\), genuine AP regulator, and the actual ordered dual-top insertion and bounded spatial profiles agreeing on both seam endpoints as in B02_NATIVE_INTERIOR_NULL_SECOND_THERMAL_READER_0712.md. All constants below are uniform in \(T\) for a fixed bound on spatial profile entries and on the number/norm of chosen half probes. This is a result about this half-normalized probe Gram, not the original unrestricted normalized RP defect.

## Uniform expansion at actual growing \(T\)

Put \(\varepsilon=\beta^{-1/2}\). Use exactly the earlier common two-cut saddle normalization and positive exact half-only factors. In the true retained product law over temporal sheets, each internal sheet is individually normalized; crossing sheets have their true unnormalized measures after common saddle scaling. They remain distinct across profiles where appropriate. Then for bounded coefficients with \(\sum_a c_a=0\),
\[
 \sum_{ab}\overline c_a K_{ab}(\varepsilon)c_b
 =\varepsilon^2\sum_{ab}\overline c_a\,\mu_{0,ab}(J_2)c_b+
 O\!\left((\sum_a|c_a|)^2\varepsilon^3
                 (1+\log(1/\varepsilon))^{C}\right),
 \tag{1}
\]
where \(\mu_{0,ab}(J_2)\) is the original native second coefficient in that note. In particular its reduced contribution tends to zero in this class at the prescribed \(\beta\asymp\log N\), without assuming uniformity of a fixed-\(T\) Taylor remainder.

**Locality clipping on the true histories.** Select the union of the two seam neighborhoods of temporal radius \(L\), including all their touched sheets. Write each true sheet \(g_{t,x}=h_t\exp(\varepsilon\xi_{t,x})\) with \(h_t=g_{t,o}\); the principal shape logarithms exist outside a Haar-null set. On sheets outside the union replace only the shape by zero, keeping the true root \(h_t\) and all actual spatial links, profile and source rows. This keeps the original collar strict at all modified faces once \(\varepsilon\) is small: a modified temporal plaquette is formed from one such sheet with constant root and two endpoint spatial links both \(O(\varepsilon)\) from identity in the nominated frames. No temporal plaquette touches two sheets, and spatial plaquettes do not change. Thus the genuine original and clipped Wilson signs each have the uniform native donor gap. The fixed enclosing resolvent contours have an exponential weighted Schur estimate, from conjugation by an exponentially growing one-Lipschitz weight and the uniform gap of the finite-range donor. A contour resolvent difference between the two endpoints inserts the bounded operator \(X-X_{\mathrm{clip}}\) supported on the complemented time region. Its contribution to any of the four actual seam rows is \(O(e^{-cL})\): both resolvents have exponential tails, and their off-diagonal blocks may be bounded by the operator weighted estimates with no volume factor. Same-half and crossed entries use endpoints on the same two nominated cuts, so their differences obey the same bound. The original ordered Pfaffian is a bounded finite polynomial of these entries, and clipping costs \(O(e^{-cL})\) in it. Clipping is only a comparison for that polynomial; **no sheet weight or measure has been replaced by the clipped history**.

**Uniform sheet tails and replacement error.** At fixed root \(h\), the true single-sheet Wilson action in the compact graph dominates \(c\sum_x d(h,g_{t,x})^2-C\varepsilon^2\). Indeed each temporal plaquette distance differs from a neighboring temporal-link distance by \(O(\varepsilon)\), and rooted graph paths have bounded length (the spatial box is fixed). The lower comparison cube of sizes \(O(\varepsilon)\) in the seven nonroot sites is strictly inside the actual positive collar and contributes \(\asymp\varepsilon^{21}\), uniformly in \(h\) and admissible bounded profiles. The exact collar upper, bounded Haar chart Jacobian and Gaussian comparison give
\(\Pr(\max_x|\xi_{t,x}|>R)\le C e^{-cR^2}\), uniformly both for the normalized internal sheets and in their common-saddle-scaled unnormalized cut measures. The same tail holds for the actual Gaussian limit. On the clipped window \(\max|\xi|\le R\), expansion of the exact Wilson exponent and real collar/Haar gives relative factor \(1+O(\varepsilon(1+R)^C)\) against its original Gaussian, including the actual anchor tilt. This follows because each fixed sheet has finitely many faces, the action starts at quadratic order in its links and normalized root shape, and \(\beta=\varepsilon^{-2}\). The actual fixed-cut scaling removes the common \(\varepsilon^{21}\); the common smooth collar constant is retained. The same quantitative comparison holds after normalization of each internal sheet, by integration and the tails. For \(O(L)\) active sheets the total error is \(O(L\varepsilon(1+R)^C+L e^{-cR^2})\) in comparing bounded or polynomially dominated local coefficients, with a further polynomial factor in \(R\) for the latter.

**Taylor and matching coefficient.** Set \(L=A\log(1/\varepsilon)\), \(R=A'\sqrt{\log(1/\varepsilon)}\) with fixed constants sufficiently large; take all sheets if neighborhoods cover time. The bad event among active sheets has mass \(O(L e^{-cR^2})\) and the full original four-slot Pfaffian is uniformly bounded there. On the good event, the actual clipped family has uniform operator-norm Taylor bounds \(O((1+R)^j)\) up to order three on the donor and sign, independent of \(T\): each row has a fixed stencil; for parameter of size \(c/(1+R)\) its complex donor remains in the uniformly gapped contour by a Schur bound. Thus the local Pfaffian expansion error is \(O(\varepsilon^3(1+R)^C)\). The cut-local constant and linear coefficients have exactly common expectations under the true untrimmed finite-\(\varepsilon\) laws and cancel in the null combination. On rare events they are bounded by at most polynomial local shape factors, so one may restore those expectations using the same tails. The exact second coefficient is unchanged by clipping the remote **shapes**: its two primitive return vertices and direct terms only use the fixed finite cut neighborhoods, while all nonlocal dependence uses base root anchors, which clipping did not change. For replacing its *law* by \(\mu_0\), truncate the native hard Laurent powers to \(|k|<L-C_0\); the previous annulus bound incurs \(O(e^{-cL})\) times a fixed polynomial in local shape variables. This truncated coefficient depends only on the active sheets. The pointwise local law comparison above then costs multiplied by \(\varepsilon^2\), proving (1). No full-product comparison loses a factor of \(T\), and no pure Wilson or frozen Pf law replaces the actual ordered probe.

If the profile pairs agree locally and differ only far in the interiors, combine (1) with the prior exponentially weak winding estimate. In particular the reduced null contribution in that subclass is \(O(\varepsilon^2(3/4)^{T-10}+\varepsilon^3\operatorname{polylog}(1/\varepsilon))\). Neither (1) nor this bound identifies a uniform ratio between the chosen reduced Gram, arbitrary admissible test norms, and the original common physical denominator. Accordingly they do not imply full/cofinal B02 acceptance.

## Exact computable sign interval for a prescribed two-profile second coefficient

Choose the actual two half profiles rational in the rooted frames, with common seam endpoint data, and \(c=(1,-1)\) (or rational coefficients). Use the same primitive \(J_2\) and AP orientations in the earlier note. Start with the actual Gaussian-Haar action, not a new Gaussian ansatz. For a sheet with leading adjoint anchor \(R\), rooted incidence \(D\) and diagonal positive original plaquette multiplicities \(W\), define
\[
 L=D^{\mathsf T}WD,\quad \Pi=I-DL^{-1}D^{\mathsf T}W,\quad
 \overline\xi=-L^{-1}D^{\mathsf T}W(B_+-R^{-1}B_-).
\]
The nonroot shape has mean \(\overline\xi\), covariance \(L^{-1}\otimes I_3\), and the exact marginal anchor tilt after omitting endpoint-only constants is \(\exp\ell(R)\), with
\(\ell(R)=\langle\Pi B_-,R\Pi B_+\rangle_W\).
This follows by completing one genuine rooted square; the factor \(\exp[-(\|\Pi B_-\|_W^2+\|\Pi B_+\|_W^2)/2]\) belongs to the exact half normalization or the shared positive cut scale. Keep each internal normalization \(Z_t=\int\exp\ell_t(R)\,dH\) separately. In fact \(Z_t\ge1\) since \(\int R\,dH=0\) and Jensen. No pair-dependent cut normalization is divided out. Perform all required shape expectations by the exact covariance and mean, since the primitive expression has degree at most two in the shapes. All scalar coefficients are rational for rational profiles. AP signs stay in the temporal shifts of the polar reader.

Here is a rational operator approximation with an explicit error. On \([1,49]\), containing the actual spectrum of \(A_0=X_0^\dagger X_0\), set
\[
 q_K(\lambda)=\frac17\sum_{j=0}^{K}\frac{\binom{2j}{j}}{4^j}(1-\lambda/49)^j,\qquad
 a_H(q)=\frac12\sum_{j=0}^{H}\left(\frac{1-q}{2}\right)^j.
\]
Then \(1/7\le q_K\le\lambda^{-1/2}\le1\), and
\(\sup|q_K-\lambda^{-1/2}|\le7(48/49)^{K+1}\).
On \([1/7,1]\),
\(\sup|a_H(q)-(1+q)^{-1}|\le(3/7)^{H+1}\).
Approximate \(g_1\) and \(g_2\) respectively by
\(q_K^2a_H(q_K)\) and \(q_K^2(1+2q_K)a_H(q_K)^2/2\). Their sup errors are bounded, for example, by
\[
 e_{KH}=100\big((48/49)^{K+1}+(3/7)^{H+1}\big)
\]
by a derivative bound on \(q\in[1/7,1]\) and the displayed geometric tails. Functional calculus makes these genuine operator-norm errors uniformly over the native root histories. Multiplying in the actual order and using \(A_1=X_0^\dagger Y+Y^\dagger X_0\) bounds the absolute coefficient error by \(C e_{KH}\mathbb E(1+\|Y\|_F^2)\) times the fixed positive cut masses. This moment admits a rational upper from \(\overline\xi,L^{-1}\), using \(|R_{ij}|\le1\) and Frobenius entrywise bounds on the literal finite matrices. For a finite rational input all such upper constants may be computed directly.

Now every term is polynomial in the true anchors, which are quadratic in unit quaternions. Approximate the product tilt \(\exp(\sum_t\ell_t)\) by one Taylor polynomial, and each \(Z_t\) by its one-sheet version, with rigorous uniform remainder \(2^{2\lceil M\rceil+2}M^{s+1}/(s+1)!\) if \(M\) is a rational absolute upper bound on the corresponding exponent and the degree is \(s\). A polynomial integrand error multiplies only its computable absolute coefficient sum because unit quaternion coordinates have modulus at most one. Each independent normalized Haar moment on \(S^3\) is exact rational: odd components vanish and
\[
 \mathbb E\prod_{j=0}^3 u_j^{2a_j}
   =\frac{\prod_j(1/2)_{a_j}}{(2)_{\sum a_j}}.
\]
This follows by integrating a Gaussian in polar coordinates. Using this rule, the numerator and denominators are finite rational contractions. Divide numerator intervals by the separate positive internal normalizer intervals, intersecting each denominator with \([1,\infty)\), and form the two-profile mixed difference with exact coefficient signs. Both multiplier and tilt errors tend to zero with the stated parameters. Thus any nonzero second coefficient admits a terminating **sign certificate**, with no conventional numerical tolerance or model source. If the coefficient vanishes the method need not terminate at a strict sign.

The executable companion replays 68,944 exact checks of exact rational/finite-field rooted Gaussian projection, Haar moments, finite geometric approximants and locality budget arithmetic. It neither evaluates a nonzero physical interval nor assigns score. The remaining physical question is the sign and normalization outside this restricted profile family.
