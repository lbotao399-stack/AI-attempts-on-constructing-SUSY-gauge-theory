# A surviving physical covariance in the exact native Wilson coarse fiber

Same original complete Wilson–Majorana Ward polynomial, physical absolute weights \(A=\sum_j\lambda_j|F_j|\), AP seam and Wilson action as PR #268. No overlap import. This note refutes decorrelation based only on separation of the private fine stars when their common retained-product constraint uses one shared solved link. It also gives the exact leading \(O(p)\) collective variance on that concrete family. All high-stiffness limits below are fixed cutoff, not simultaneously \(N\to\infty\) at \(\beta=4\log N\).

## 1. Actual source-bearing shared-solved fiber with disjoint private star geometry

Use \(N=36\), with the intermediate negative-mass comparison anchor \(m=-2/11\) in the original native Ward fixture, not the distinct near-pole target \(m=-1/2592\) nor a proof of a tuned mass. The raw source in the original five-link exact Haar test (runner /agent_notes/lattice/2026-12-05-0212-native-five-link-light-runner.mjs and exact interval record /agent_notes/lattice/2026-12-05-0242-native-m2-11-case-101.ndjson) has its first component strictly positive after the genuine three-spectator integral at fixed marked source pair. Hence by continuity there exists at least one fine field of that fixture with \(F_\alpha\ne0\); this uses the certified raw interval, not a signed numerical guess or a claim about the unmarked partition. Only the stated same-bond links at clocks \(0,3,5,6,11\) can be nontrivial in that witness. Fix one such exterior field. The density used here retains the actual source polynomial of that fixture **with all released stars added to the sea and to any affected current rows**; those new sources are not frozen when links change. At their identity values the function agrees with the existing witness exactly.

Take a retained length-nine straight **spatial** coarse edge at time \(18\) from the actual double blocking (the Wilson exact_blocking.md at 8dacbdc8b7edef99362347318f66de3fa810fbcd, Sections 2 and 5). At actual final retained product identity use the usual free-Haar coordinates and solve the last edge. Release free links \(q\) and \(r\) at axial offsets \(0,3\), and take the last link at offset \(8\) as solved; the other six factors are identity. Associativity and Haar invariance give precisely independent **reference coordinates** \(dq\,dr\) and solved fine link \(s=(qr)^{-1}\), not an independent physical density. The three elementary plaquette stars are site-disjoint: an oriented spatial plaquette containing a positive \(\mu\)-link lives on the two neighboring \(\mu\)-coordinate planes of that link, and offsets \(0,3,8\) have disjoint pairs of planes. Their six frozen staples are identity because the original source field is supported only on the stated distant clocks. Thus the exact Wilson factor, after the irrelevant common frozen factor is removed, is
\[
w_\beta(q,r)=\exp[6\beta\{q_0+r_0+(qr)_0\}].
\]
No two selected moving links occur in any common elementary plaquette. The coupling comes entirely from the **same solved link**, not from double-counting a Wilson action term, not from finite-volume boundary effects, and not from using a one-link conditional law as a joint law.

The exact complete \(F_j(q,r)\), including all Pfaffian, AP, and marked contact factors after actual construction of \(s\), are continuous finite polynomials. At \(q=r=1\), \(A_*>0\) and \(F_\alpha(1,1)\ne0\) by the actual fixture. Thus the exact conditional positive law here is \(w_\beta A\,dq\,dr/Z_A\); the raw signed source law for \(F_\alpha\) also has a nonzero conditioning normalization for all sufficiently large \(\beta\). It is not replaced by a pure-gauge law at any finite \(\beta\).

## 2. Surviving covariance through the complete physical weights

The scalar sum \(q_0+r_0+(qr)_0\) has its unique maximum 3 at \(q=r=1\). Use local quaternion coordinates \(q=(\sqrt{1-|u|^2},u)\), \(r=(\sqrt{1-|v|^2},v)\) and set \(\xi=\sqrt\beta\,u,\ \eta=\sqrt\beta\,v\). The exact quaternion scalar identity \((qr)_0=q_0r_0-u\cdot v\) gives the rescaled limiting exponent
\[
 -6(|\xi|^2+|\eta|^2+\xi\cdot\eta).
\]
Compactness gives a strict Wilson exponent gap away from the unique maximizer. On a sufficiently small neighborhood the Taylor Hessian bounds above and below a positive quadratic and the smooth normalized Haar Jacobian is bounded; the tilted denominator is bounded below by a fixed positive multiple of \(e^{18\beta}\beta^{-3}\) using \(A_*>0\). Dominated Laplace comparison proves convergence for bounded probes in these scaled variables and for any fixed polynomial moments, with the far region exponentially suppressed. It is identical for the signed normalizing \(F_\alpha\), by the nonzero value at the maximizer and bounded absolute far contribution. Hence for each of the three spatial quaternion components the covariance matrix is
\[
\frac1{18}\begin{pmatrix}2&-1\\-1&2\end{pmatrix}.
\]
The standardized cross covariance survives at \(-1/2\). This statement concerns physical Haar-conditioned measures on the actual fiber; it is not a claim that an arbitrary gauge-fixed signed Pfaffian is a probability.

There is a bounded gauge-invariant version of this obstruction. Complete a fixed elementary plaquette through each free link with its three frozen identity links; \(\frac12\operatorname{Tr}U_p=q_0\) and similarly for \(r\), in the chosen representative. Use \(G_q=1-e^{-9\beta(1-\operatorname{Tr}U_{p_q}/2)}\) and similarly \(G_r\), both in \([0,1]\). At large \(\beta\) their covariance under the actual normalized \(A\)-law and under the actual signed \(F_\alpha\)-quotient converges to
\[
 (4/15)^{3/2}-1/8>0.
\]
Indeed the exponential tests converge to \(e^{-9|\xi|^2/2}\) and \(e^{-9|\eta|^2/2}\); the Gaussian first determinant is \(2^3\) and the joint determinant is \((15/4)^3\). Subtracting the product gives the expression. For the signed version explicitly use \(\int w_\beta F_\alpha G/\int w_\beta F_\alpha\) in all expectations; both numerator and denominator retain the original coefficient. This proves survival for actual Ward-source-weighted gauge probes, not a claim that components of the normalized signed row \(F/A\) themselves have nonzero unscaled covariance as \(\beta\to\infty\). The latter converge to their saddle values. Small frozen-exterior perturbations preserve the strict saddle and nonzero phase/covariance by the implicit function theorem and compact gap, so the mechanism is not confined to one measure-zero exact exterior.

## 3. Collective covariance at a shared solved link

With \(p\) free stars along one longer retained product whose physical stars and solved star are pairwise geometrically disjoint and have identity staples, the same calculation gives Wilson exponent with scalar term \(\sum_i(q_i)_0+(\prod_iq_i)_0\). In quadratic order about the identity the product scalar is \(1-\frac12|\sum_i u_i|^2\). For any fixed \(p\) and cutoff, with a nonzero original source amplitude at the saddle, the limiting covariance of the scaled quaternion vectors is
\[
 \frac16\left(I_p-\frac{{\bf1}{\bf1}^T}{p+1}\right)\otimes I_3 .
\]
Hence a sum of vectors has per-component variance \(p/[6(p+1)]\), while the sum of gauge-invariant energies \(\sum_i\beta(1-\operatorname{Tr}U_{p_i}/2)\) has limiting variance \([(p-1)+(p+1)^{-2}]/24\) by the Gaussian fourth-moment identity. Two distinct stars' normalized energy correlation is \(1/p^2\) although each sphere is privately released. This gives an explicit collective cancellation and variance linear in the number of moves on this genuine fiber, rather than a worst-case \(p^2\) bound, but only at the indicated fixed-cutoff Laplace limit. The missing simultaneous-scale control cannot be bought by assuming p-independent Taylor remainders or by applying an identity about reference Haar factorization to the conditional law.

## 4. Distinct solved links: controlled cross propagation leaves an identifiable mixture covariance

For a genuinely separated pair with **distinct** solved links, freeze a common exterior and use a genuine baseline fine field \(U_0\) on that exterior where the original full \(M_0=CD_W(U_0)\) has confirmed singular gap \(g>0\). This is a hypothesis on a single actual heavy or separately certified light anchor, not a gap on all released links or on any killed core. A local change of either released group (including its solved edge) contributes a skew \(\Delta_A(x),\Delta_B(y)\) supported on corresponding finite site rims \(A,B\). If their complete plaquette supports are disjoint, the Wilson factor on that actual fiber splits exactly into \(W_A(x)W_B(y)\). From this step alone no physical law factorization follows.

Use the original Berezin Gaussian at \(U_0\), with its exact normalization \(\operatorname{Pf}M_0\); the free covariance \(G_0\) is its signed convention for \(M_0^{-1}\), and estimates are insensitive to that convention. The full finite polynomial at released links is exactly the Wick evaluation at this *single baseline* of the original ordered source times the two Grassmann polynomials \(\exp(\pm\lambda_A^T\Delta_A\lambda_A/2)\), \(\exp(\pm\lambda_B^T\Delta_B\lambda_B/2)\) with the true sign. Their expansion terminates, and no inverse is taken at any changed field. For a source term whose actual root support lies in the two separated regions (enlarge the rims to its support), expand its actual finite coefficient into a sum of products of local link functions and split its ordered Grassmann monomials into \(A\)- and \(B\)-pieces with their required exchange signs. The argument requires this support split; terms with sources traversing both regions or a nonlocalized spatial sum are not silently replaced by such a term. They must be separately expanded at their actual roots and bounded, or kept in the residual.

If \(R=\operatorname{dist}(A,B)\) on the actual periodic site graph, including the AP seam, Combes–Thomas gives
\[
 \|1_A G_0 1_B\|\le (2/g)e^{-aR}
\]
for \(a\) depending only on \(g\) and the finite-range coefficient bounds. For completeness conjugate by \(e^{a f}\), where \(f\) is graph distance to \(B\). Every native Wilson hop changes by at most \((e^a-1)\) times its original uniformly bounded norm; a row/column Schur bound gives \(\|e^{af}M_0e^{-af}-M_0\|\le C_W(e^a-1)\), independent of volume. Choose this \(\le g/2\) and invert by the Neumann lemma. The charge matrix is site-local and the seam sign changes no bound.

For two local Grassmann monomials of total degree \(2n\), the difference between full Wick and the product of separate Wick restrictions is precisely the matchings with at least one cross contraction. If both local degrees are even, every nontrivial matching has **at least two** cross contractions. If both are odd, their separate means vanish and the actual physical leading term can have **one** cross contraction; retain this signed propagated term where it is the observable. Each matching has magnitude \(\le (2/g)^n e^{-kaR}\), where \(k\) is its number of crosses. At fixed rooted degrees there are at most \((2n-1)!!\) matchings; sum with the exact absolute coefficients of the two terminating local polynomials. This establishes, separately for each correctly localized source term, a full-native covariance error of order \(e^{-2aR}\) in the even–even case, \(e^{-aR}\) in the odd–odd case, with the complete baseline Pfaffian and contact coefficients retained. These are relative to the given baseline and cannot pay a native endpoint sign whose full signal is itself a one-cross odd contraction.

In particular, for components fully covered by this split, the comparison \(\widetilde F_j\) obtained by removing only the cross matchings is a **finite sum** of known separated factors. The actual absolute reference is within TV \(\le \int W_AW_B\sum_j\lambda_j|F_j-\widetilde F_j|/Z_A\) of its normalized decoupled-Wick version if both denominators are nonzero (use the actual \(Z_A\); if the error is less than \(Z_A\), the comparison denominator is automatically positive). This does not imply independence even at zero cross-propagator error. In the favorable one-product-per-row case \(\widetilde F_j=\operatorname{Pf}M_0\,u_j(x)v_j(y)\), the decoupled measure is precisely a finite mixture of physical product densities proportional to \(W_A|u_j|\,W_B|v_j|\), with tag weights proportional to \(\lambda_j(\int W_A|u_j|)(\int W_B|v_j|)\). Thus for bounded local probes \(f(x),g(y)\) its covariance is the **between-tag** covariance of their two tag-conditional means. It can survive with perfectly factorized component densities. In the actual multi-term case the absolute value of a signed sum is retained, and there need not even be this product-mixture representation.

For any true nonnegative two-star density \(p\) with integral \(Z\), without choosing a comparison, the exact normalized diagnostic for bounded local probes is
\[
 \operatorname{Cov}(f(x),g(y))=
 \frac1{4Z^2}\int(f(x)-f(x'))(g(y)-g(y'))
  [p(x,y)p(x',y')-p(x,y')p(x',y)]\,dx\,dy\,dx'\,dy' .
\]
Average the independent two-history covariance with the swap of the two \(y\)-coordinates to prove it. For the constrained shared-solved fiber above this cross-balance determinant is already nontrivial in the true Wilson factor; for distinct solved links it tests precisely the remaining source/Pfaffian or tag contribution. It is not a pointwise positivity claim and cannot be evaluated by replacing two histories with one. The mass choice, local support restrictions, and nonzero physical determinant/channel margins remain explicit. No new score gates close.

## 5. Finite-stiffness, bounded-incidence volume concentration in the true same coarse fiber

Use the actual first ordered three-link Haar blocking at any fixed coarse exterior, with genuine free coordinates \(x_1,\ldots,x_M\) that are allowed to vary; freeze all other coordinates. The original complete Ward polynomials have degree in each such coordinate bounded by \(D\) at the fixed physical mark orders, independently of fine volume (per-coordinate variation changes one free and at most one solved link, finite incident sea rim; all local source words retain their exact bounded degree). The weights \(A=\sum_j\lambda_j|F_j|\) keep the entire source and sea dependence. Assume this coarse exterior has positive absolute normalization, and use its actual conditional law \(\nu\), not reference Haar or its pure-gauge tilt.

Define the plaquette interaction graph on these released coordinates: connect two if an original Wilson plaquette, including its solved links, depends on both coordinates. For the actual first step every fine link depends on at most two free coordinates at fixed coarse products, every plaquette on at most eight, and a free coordinate touches at most twelve plaquettes. Thus greedy coloring uses \(K\le85\) colors (or the observed smaller graph degree plus one). In particular coordinates sharing a solved link are in different colors, even if their geometrical private stars are far apart. On any one color, freeze the complement. Each one-coordinate Wilson exponent is linear in the free quaternion, with actual staple center \(q_i^*\), stiffness \(a_i\le12\beta\) and \(r_i=(1+a_i)^{-1/2}\), by the earlier actual-fiber argument. These \((a_i,q_i^*)\) are fixed throughout updates of this color; *none* of the complete Ward coefficients are asserted to factor.

Define measurable native bad flags \(B_i=1_{\{|q_i-q_i^*|>Rr_i\}}\), with the true conditional centers, and native local kinetic readings \(X_i=(1+a_i)|q_i-q_i^*|^2\). Their distributions under an exact one-coordinate heatbath conditional of \(\nu\) obey the source-weighted bounds of the previous exterior-ratio packet:
\[
 E[B_i\mid\text{others}]\le p_D(R)
  :=\min\left(1,\ C_D\int_R^\infty (1+t)^{2D}t^2 e^{-t^2/4}\,dt\right),\qquad
 E[e^{\theta X_i}\mid\text{others}]\le M_D(\theta)<\infty,\quad0\le\theta<1/4.
\]
The exponential-moment statement follows by integrating the same tail; \(M_D(\theta)\) is independent of the exterior, mass, and \(\beta\) in the fixed route and degree scope. If all conditional rows vanish identically the corresponding rest-coordinate event has zero \(\nu\)-weight; no arbitrary normalized chart is needed.

Start the Gibbs scan at the original conditional \(\nu\) law and update every coordinate in the given color once using its **full** \(A\)-conditional, retaining all other coordinates. Each exact heatbath preserves \(\nu\), even though the released marks can couple the entire lattice. Final flags of this color equal the sequentially sampled flags, since their own variables are not revisited and the centers depend only on the frozen complement. Each next draw, conditional on the entire past, has the same proven bounds. Consequently the actual final stationary conditional law satisfies
\[
 E_\nu e^{\theta\sum_{i\in C}B_i}\le(1+p_D(R)(e^\theta-1))^{|C|},\qquad
 E_\nu e^{\theta\sum_{i\in C}X_i}\le M_D(\theta)^{|C|}.
\]
Both are conditional-uniform in the complement and therefore valid after integrating it in the original same coarse fiber. No product approximation to the physical marks has been used.

Hölder across the \(K\) colors (not independence) gives
\[
 E_\nu e^{\theta\sum_i B_i}\le
 (1+p_D(R)(e^{K\theta}-1))^{M/K},\qquad
 E_\nu e^{\theta\sum_i X_i}\le M_D(K\theta)^{M/K}.
\]
For \(p_D(R)<\rho<1\) the actual native bound is
\[
 \nu\{\#\mathrm{bad}\ge\rho M\}
 \le \exp[-(M/K)D_{\rm Bern}(\rho\Vert p_D(R))].
\]
And for any \(\eta<1/4\), \(\nu\{\sum_iX_i\ge sM\}\le\exp[-(M/K)(\eta s-\log M_D(\eta))]\). These are genuine volume concentration estimates on a bounded-incidence collection at **finite \(\beta\)**, not a sum of volume-many worst-case one-move TV errors. They are centered at the actual local constrained Wilson staple, not an absolute chart on the fine field. They do not imply variance \(O(M)\) about the full actual mean for arbitrary exterior correlations; centered scan martingale differences do have variance \(O(M)\) by conditional second moments, whereas the conditional means themselves require separate mixing. For any one retained **signed** row numerator, the bad-region absolute contribution relative to the actual positive full-row normalization obeys the same tail since \(|Y_j|\le A\); conversion to its own signed normalization still requires the exact sign-to-absolute margin. This bound is uniform across positive-normalization coarse exteriors at the actual first step, so one may integrate the actual pushforward without replacing it by a new gauge law. Iterating through many physical scales still requires re-establishing bounded per-coordinate degree and incidence and identifying the flowed cutoffs; the unchanged endpoint sign remains open.

For the physical \(N=36\) chart, a checked period-six coloring uses only \(K=13\) colors. The replay constructs the actual dependence graph on the \(6^4\) periodic tile in lexicographic edge order, solves the actual third links, and greedily colors it. Its maximum degree is 43 and it produces 13 colors. Repeat this color pattern on any physical torus whose extents are multiples of six, in particular \(36^4\). To verify no wrap collision, lift any single plaquette and its two interacting free-coordinate origins to their common local coordinate cover. Plaquette link origins differ by at most one in each coordinate, and a free-coordinate origin influencing a solved link lies at most two axial steps from that link. Therefore the two distinct lifted origins differ by at most five in each coordinate. If orientations agree, they cannot identify to the same coordinate modulo six unless identical in the actual graph; if orientations differ, their edge labels remain distinct. The two variables map to an interacting pair on the tile because the actual solve rule has period three. This proves the repeated 13-color assignment, not just an experimental coloring on \(N=6\). Use the general 85-color estimate on incommensurate compatible periods.

## 6. Root-centered actual history innovations have no volume loss

The same native one-link tail controls stochastic drift around its predictable conditional means. Run any predictable sequence of **true** \(A\)-heatbath updates at fixed retained coarse products. At step \(j\) a real test \(f_j(q)\) may depend predictably on the incoming gauge history, with chord-Lipschitz constant \(\ell_j\) in the released quaternion (e.g. a signed variation of the adjoint parallel transport paired with a bounded rooted covariant tensor). Define \(Y_j=f_j(q_j^{\rm new})-E[f_j(q_j^{\rm new})\mid\mathscr F_{j-1}]\). Here the conditional expectation is in the actual native source-tilted law, including the solved link. With \(r_j=(1+a_j)^{-1/2}\), the previous tail gives
\[
 \mathbb P\bigl\{|f_j(q_j^{\rm new})-f_j(q_j^*)|>t\ell_j r_j
          \mid\mathscr F_{j-1}\bigr\}\le C_D e^{-c_Dt^2}.
\]
To obtain a centered all-\(\theta\) mgf, take an independent draw in this same **conditional** law, use Jensen to replace \(Y_j\) by the difference of the two independent values, and note the difference is symmetric and has Gaussian tail by a union bound. Integrating that tail bounds its \(2n\)-th moment by \(C_D(C_D\ell_j^2r_j^2)^n n!\). Since \((2n)!\ge(n!)^2\), the cosh series and \(1+C(e^x-1)\le e^{Cx}\) for \(C\ge1\) give
\[
 E[e^{\theta Y_j}\mid\mathscr F_{j-1}]
 \le e^{C_D\theta^2\ell_j^2 r_j^2}
 \quad(\theta\in\mathbb R).
\]
Thus \(\exp\{\theta\sum_{j\le k}Y_j-C_D\theta^2\sum_{j\le k}\ell_j^2 r_j^2\}\) is a true nonnegative supermartingale. At a deterministic bound \(v\) on \(\sum\ell_j^2 r_j^2\) (or on the event it is at most \(v\), via the same exponential bound), the two-sided tail for the sum is \(2\exp[-t^2/(4C_D v)]\). This is centered history control, with actual source-driven biases in the subtracted predictable means rather than discarded.

For one pass of rooted move weights \(\ell_j\le C(1+d(o,x_j))^{-3}\) at bounded incidence per site, \(\sum\ell_j^2\) is uniformly bounded in four dimensions since the shell count is \(O((1+d)^3)\). Hence this root-centered innovation has an all-volume variance proxy. On actual histories where each active staple satisfies \(|h_j|\ge h_*>0\), it is \(O((\beta h_*)^{-1})\); otherwise retain the explicit predictable \(r_j^2\) or stop before the variance budget is exceeded. This does not prove a lower stiffness on the actual flowed histories and does not apply a link-Lipschitz bound to \(F_j/A\) at its zeros. Matching the remaining predictable centers to a signed Ward derivative is a separate, currently missing physical step. 

