# One-loop bound with genuine real background supports for normalized W5

Keep the original normalized arithmetic W5 block, original unit pin, and complete retained and universal original fine-coordinate Grassmann sources of the [fixed-center formula](wilson_w5_exact_one_loop.md). Fix a constant \(A<\infty\). There are \(a,c,g_A,r_\eta,C_A>0\) such that for every \(0<g\le g_A\), the full one-loop formula (1) there holds with
\[
       \|{\cal E}_2\|^{\rm real}_{a,cg,2,r_\eta}\le C_A g^2
                                                                  \tag{1}
\]
on real coarse bases with intrinsic curvature \(\delta(V_0)\le Ag\), all compatible finite tori and all allowed holonomies. This version uses a locally constructed multiplicative chart and its stationary Hessian and Haar factor. Their product gives the same stationary Gaussian scalar as in the additive chart.

The superscript “real” imposes more than an analytic Taylor bound at each fixed base. Each error atom is a function only of the **actual real retained links and their Pauli marks in its declared connected support**, and of its declared fermion source coordinates. In the rooted sum, put the supremum over the admissible real links inside the sum of weighted complete atom norms. All support decompositions below can use the same deterministic choices of local boxes, paths and polymer labels over the stated domain. The theorem is a single-step output on this shrinking real curvature cone. It does not assert the same real-support remainder on all compact retained backgrounds.

## 1. A truly local fine center at a fixed distance cutoff

In the original W5 corner staircase chart, write \(G_g(V_0,u)\) for the exact normalized dimensionless gauge action with its field-independent vacuum extracted. Its real common small chart has a uniform positive Hessian interval \([h_0,h_1]\) for sufficiently small curvature and uniformly small \(u\). At the actual stationary point this follows from [the full relative estimate][relative]. Uniform local third derivatives and the small stationary estimate allow a smaller common ball about zero with the same gap up to fixed constants. For all \(u\) in this ball the Hessian is a finite-range operator on fine nonforest slots, since the actual Wilson faces and arithmetic normalizers have fixed path supports. This holds for the full denominator at small \(g\), by its uniform analytic bound near an arithmetic average of norm one.

Start at \(u^{(0)}=0\) and make \(R\) updates
\[
 u^{(n+1)}=u^{(n)}-\lambda^{-1}
                         D_uG_g(V_0,u^{(n)}),                 \tag{2}
\]
with a fixed \(\lambda>h_1\). Let \(u_*\) denote the actual small real stationary solution. If the iterates lie in the common ball, their errors obey
\[
 u^{(n+1)}-u_*=(I-\lambda^{-1}H_n)(u^{(n)}-u_*),
\]
where \(H_n\) is the real Hessian averaged on the segment between \(u^{(n)}\) and \(u_*\). The \(H_n\) have the same range and spectral interval. The product of the first \(n\) matrices has operator norm at most \(q^n\), \(q=1-h_0/\lambda<1\), and its row has support in a ball of radius \(O(n)\). Cauchy–Schwarz on that row gives
\[
   \|u^{(n)}-u_*\|_\infty
       \le C(1+n)^2 q^n \|u_*\|_\infty
       \le C(1+n)^2 q^n\delta(V_0).                          \tag{3}
\]
The same bound in a finite torus follows by projecting the range ball and bounding the number of distinct slots by its cover volume. The supremum of \((1+n)^2q^n\) is finite, so a small fixed real curvature rectangle makes the right side and \(\|u_*\|_\infty\) fit the common ball. This proves (3) for all \(n\) by induction.

Put \(u_{\rm loc}=u^{(R)}\). For each fine edge this is a literal function of the coarse links in a fixed ball of radius \(O(R)\), since every update in (2) uses the original finite path factors. Its complete local real values are used as a single input function on that ball. The true stationary inverse is not needed to assign these supports. Set
\[
 U_{\rm loc}=E(V_0)e^{iu_{\rm loc}\cdot\sigma/2},\qquad
 U=U_{\rm loc}e^{iw\cdot\sigma/2}
\]
in the real fine forest chart, edge by edge on the independent links. The original tree links and original independent orbit frames are kept. Haar invariance makes this an exact change of coordinates on the full compact integration space. Its principal \(w\)-domain and its normalized Jacobi density \(J(w)\) are independent of \(U_{\rm loc}\), including the hard indicators. It uses no complex change of the integration contour. For external marks the chart is frozen at the real \(V_0\) and only the terminal link argument changes.

Use \(G(w;V^\zeta)\) for the gauge action in this chart. In physical fine variables set
\[
 b_0=D_wG(0;V_0),\qquad H=D_w^2G(0;V_0),\qquad
 b(\zeta)=b_0+
 \left.D_w \big(G(w;V^\zeta)-G(w;V_0)\big)\right|_{w=0}.
                                                                  \tag{4}
\] Equation (3) and the uniform finite local Hessian bound imply
\(\|b_0/g\|_\infty\le C A(1+R)^2q^R\); the change from additive to multiplicative physical gradients uses only bounded one-edge analytic coordinate derivatives. Each \(b_0\) entry has actual coarse support of radius \(O(R)\). The extra marked force at Pauli radius \(s=cg\), divided by \(g\), has norm \(O(c)\) on its actual finite local supports. The real \(H\) has a common gap, fixed fine range, and actual coarse support in comparable local boxes. Its spectral bound in multiplicative coordinates follows either by the small chart Hessian bound and its coordinate differential, plus an \(O(\delta)\) force term from the coordinate change, or by the direct Wilson-plus-pin Hessian at zero and small finite local perturbations.

Before setting the linear term at \(u_*\) to zero, the relative-action proof subtracts the value and the first derivative of every local factor, using only that the chosen reference faces and pin defects are small. It therefore applies to \(U_{\rm loc}\) and gives
\[
 c_0\|w\|_2^2\le
 G(w;V_0)-G(0;V_0)-b_0[w]\le C_0\|w\|_2^2                     \tag{5}
\]
on the whole real principal \(w\)-domain. For clarity, the relative forest chord estimate holds for any small reference \(U_{\rm loc}\) by the same path subtractions. The entropy remainder in a rough collar costs \(O(g^2\log(2+g^{-2}))\sum|w|^2\), and on a small collar it has the uniform \(O(g^2)\) second-derivative bound. These estimates prove (5) directly in the new chart. Its local scalar factors depend on finitely many real coarse links even at zero arithmetic average. In particular no uniform complex relative radius for the global rough denominator is used.

## 2. Exact finite-range whitening has actual local real coefficients

Let \(T=P_N(H)\) be a positive finite polynomial approximating \(H^{-1/2}\) on its common spectral interval. The exact substitution is \(w=gT\phi\). The polynomial and determinant are real at the integration base. Its range in \(\phi\) variables is \(O(N)\), and its real coefficient at every position depends only on a ball of radius \(O(N+R)\). Its spectral condition number is uniform, so (5) gives the same strict relative lower bound in \(\phi\). Its unweighted absolute rows can be bounded uniformly in \(N\), for example by the finite-range power series for the inverse square root and Cauchy–Schwarz in each power's range ball. Put
\[
 \mathcal B=T^THT-I .
\]
The spectral estimate gives \(\|\mathcal B\|\le Cq_1^N\), \(q_1<1\). For each matrix entry declare the entire literal local dependence box of the polynomial coefficient. Taking the sup over real bases inside the sum of entries costs at most the polynomial count of positions and root placements. At a support exponent at most \(c'(1+N+R)^{-4}\), the resulting supported row, column and rooted bounds are
\[
 C\operatorname{poly}(N+R)q_1^N .                           \tag{6}
\]
This estimate keeps the exact cancellation in the finite polynomial coefficient. It does not assign a background-dependent numerical entry to an arbitrary short path.

Extend the real \(w\) coordinate outside each principal ball by using zero there, and add a fixed positive squared distance penalty to the **linearly subtracted** action in (5). Keep the raw common linear force separated in the interpolation. The extension agrees on the physical Haar domain, and all interpolated positive real gauge exponents after subtracting that raw linear source have a common global lower bound. Extend the original Haar factors by zero outside their principal ball. After whitening their exact hard factors depend only on the finite local real support of \(T\) and the corresponding finite \(\phi\)-cells. The extension, discontinuous hard factors and the exact original rough denominator are literal local functions. Under the original real domain changes and extensions no dependence on a real retained link outside the assigned support has been introduced.

The scalar and Majorana interpolations of the [fixed-center calculation](wilson_w5_exact_one_loop.md) now apply using (5) in place of stationary subtraction, and using \(b(\zeta)\) instead of its purely marked part. The complete unmarked \(b_0[w]/g^2\) is a product of local linear tilt factors, treated with the same small coefficient as the marked force. On good supports it is bounded by the good radius times \(C A(1+R)^2q^R+Cc\), with finite support counts. On bad collars Young's inequality spends a fixed part of the relative positive exponent. Every exact basic gauge or Haar factor now carries its literal real support. The original all-compact Majorana atoms carry the union of the needed local real boxes along their original fine labels. Fixed enlargement by these boxes costs at most a constant times their original support size, so the all-compact exponential margin supplies a smaller positive output exponent. The truncated two-mark argument of the fixed-center calculation still uses at most two unbounded Majorana marks in each nonzero coefficient, with the same Gaussian reserves.

Here are concrete consistent choices. Take large \(N\) at fixed \(A\) and take \(R\) proportional to \(N+\log(2+A)\), with a sufficiently large fixed proportionality constant. Split Majorana primitive labels at an original support length proportional to \(N\), and take the bad support radius \(D=O(N+R)\) large enough to contain the full declared primitive short supports, including their coarse labels. Choose its good threshold \(r\) polynomial in \(1+D\), large enough that \(e^{-c_0r^2 |B|}\) pays all collar volume, incidence and bad-center counts. The exact twice-rooted one-copy bounds apply with an exponent at most a fixed small constant times \((1+D)^{-8}\), further reduced so that Majorana support inflation fits its original exponential weight. All support-incidence losses in the Gaussian defect, local force and long Majorana tails are then polynomial in \(N+R\). They are beaten by (6), (3), and the long exponential tails. Choose \(g_A,c,\tau,r_\eta\) small after this fixed choice of \(N,R,D,r\), where \(\tau\) is the auxiliary two-mark radius. The actual short smooth increments \(O(g r^3)\) and the analytic terminal remainder on good supports \(O(gc r^2)\) become small. Truncation, all collars, and all actual support choices stay fixed as \(g\) decreases. Enlarging a declared support for real labels can be used consistently for the bad test even when some of its cells do not supply a \(\phi\) coordinate to that factor. This still partitions the exact original integral and only enlarges the disjoint collars. The associated normalized good Gaussian measures and bad indicators are independent of the coarse field itself. Taking the supremum of each supported coefficient before its rooted sum is justified by the displayed uniform per-label estimates.

## 3. The first derivative and its Gaussian expectation retain real links

The zero-interpolation Gaussian normalization, its mean, and the actual analytic stationary response all retain their supports. In fact \(H\) is a finite-range positive matrix with literal local real entries. Its inverse and log determinant have supported expansions using bounded finite powers at a common spectral scale, grouped into fixed contraction blocks and joined at physical matrix endpoints. Equivalently the Gaussian covariance in \(\phi\) is \(C_\phi=(I+\mathcal B)^{-1}\), with its small supported geometric remainder off the identity by (6). One may also recover \(H^{-1}=TC_\phi T^T\) exactly from the supported whitening residual. The fine-variable mean is \(m=-H^{-1}b(\zeta)\), with \(O(g)\) complete rooted and anchored norm. The analytic stationary correction in this local chart is
\[
 w_\star(\zeta)=m+O_{a,s}^{\rm real}(g^2).
\]
Indeed first isolate the supported \(H^{-1}\). The local higher force coefficients are analytic on the common smooth stationary chart, and the extra marked Hessian is \(O(s)\). Their nonlinear terms in the contraction at radius \(O(g)\) are \(O(g^2)\) with the literal support multiplication rules. This yields the actual stationary point by uniqueness and complete analytic dependence in the stated support norm. The absolute support of \(U_\star\) is obtained by the same supported insertion into \(U_{\rm loc}\).

For the nonpolynomial remainder of each local first derivative, use an explicit marginal Gaussian formula that does not freeze its real covariance. If \(Y\) is its declared real and fluctuation support, take \(\phi_Y\) on all its indicated cells, with any unneeded variables ignored by the local function. Let \(C_Y=(C_\phi)_{YY}\) and \(\mu_Y=(-C_\phi T^Tb(\zeta)/g)_Y=(T^{-1}m/g)_Y\). Relative to product standard Gaussian on \(Y\), the normalized analytic expectation has the exact density
\[
 \exp\!\left\{-\tfrac12\log\det C_Y
  -\tfrac12 x^T(C_Y^{-1}-I)x
  +(C_Y^{-1}\mu_Y)^T x
  -\tfrac12\mu_Y^TC_Y^{-1}\mu_Y\right\}.                      \tag{7}
\]
For real means it is the ordinary finite Gaussian marginal density. For complex means the equality follows by the entire Gaussian exponential, with the measurable remainder kept on its original real variables. The principal restriction of \(C_\phi-I\) retains its small supported rows. Expand \(C_Y^{-1}\) and \(\log\det C_Y\) by the geometric and trace series about the identity on \(Y\). These are convergent in the same supported algebra and all entries keep their original real coarse labels. Consecutive factors meet in their matrix endpoints inside \(Y\). No covariance matrix in (7) is replaced by a numerical coefficient independent of its real support.

Taking the absolute supported coefficient norm of the exponent in (7) costs at most
\[
 C\varepsilon\sum_{x\in Y}|x_x|^2
    +C\big(A(1+R)^2q^R+c\big)\sum_{x\in Y}|x_x|
    +C\big(\varepsilon+(A(1+R)^2q^R+c)^2\big)|Y| ,
\]
with \(\varepsilon\) the small row norm in (6), up to fixed rooted algebra constants. This uses \(2|x_i||x_j|\le |x_i|^2+|x_j|^2\), the absolute row and column bounds, and the bounded mean norm. The product Gaussian integration and a finite polynomial insertion cost at most a polynomial in \(|Y|\) times
\(e^{C(\varepsilon+A(1+R)^2q^R+c)|Y|}\). For a prescribed root outside the original \(Y\), tag one attached \(C_Y^{-1}-I\), mean, or determinant coefficient containing it. Each term originates at least at one endpoint in \(Y\). Sum the tagged coefficient in the matrix rooted norm, paying finite moments for its at most two explicit variables \(x_i,x_j\). The other exponent factors retain the same exponential majorant. More explicitly, the extra sum may be bounded by
\(\sum_{i\in Y}u_{i,x_0}(1+|x_i|^2+\sum_j p_{ij}|x_j|^2)\)
with \(\sum_i u_{i,x_0}\) uniformly bounded and summable nonnegative row \(p\) of bounded weight. The nonnegative row and root bounds used for \(u_{i,x_0}\) and \(p\) can be taken simultaneously for every \(Y\). In the inverse and trace series on a principal restriction every internal index is restricted to \(Y\). Taking absolute supported coefficient envelopes and dropping those restrictions gives the same unrestricted nonnegative series for every square submatrix. Fix one original endpoint \(i\in Y\) as the attachment before dropping the restrictions. This prevents the outer sum over \(Y\) from reusing a different rooted majorant for each restriction. The original \(\epsilon_Y\) envelope is then summed over \(Y\ni i\), with the finite polynomial and exponential margin. For trace terms there are no explicit \(x\)'s. This is the rooted attachment argument of the fixed-center formula, now including the actual covariance and determinant. It bounds exact Gaussian expectations of the measurable Taylor remainders by rooted \(O(g^2)\) with genuine real labels.

The first interpolation derivative is therefore calculated by the same Wick tree and trace terms as in the fixed-center formula, with \(m\) including the unmarked force. The stationary logarithmic fine Haar density is now \(J(w_\star)\). The polynomial Gaussian contribution combines with the exact kernel constants to give \(-S_\star^{(g)}/g^2-\tfrac12\log\det H_\star^{(g)}+\log J(w_\star)\). The fixed finite-whitening determinant cancels the determinant of its exact Gaussian quadratic, as before. All labels of \(\log\det H_\star^{(g)}\) can be kept by expanding the analytic \(O(g)\) supported Hessian change from \(H\). The difference between the stationary source factor and its first interpolated Gaussian expectation is \(O(g^2)\), since its first derivative multiplies \(m-w_\star=O(g^2)\). The exact remaining original-frame normalization is the bounded source-marker logarithmic derivative from the fixed-center proof, with its genuine stationary and real base labels unchanged. This gives (1) at every Grassmann degree, including every source contact. The second derivative is bounded by the same two-mark coefficient inequality in the complete genuinely supported algebra. There is no assertion that the original stationary factor \(\log\int e^{\Psi(U_\star,\omega)}d\omega\) equals the Haar average of its exponent.

[relative]: wilson_w5_full_relative_action.md
