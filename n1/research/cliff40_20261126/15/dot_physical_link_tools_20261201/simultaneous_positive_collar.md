# Simultaneous excision of relative Pfaffian collars at linear link cost

Use the original Wilson–Majorana law, \(3\mid N\ge36\), \(t=N/3\), \(\beta_N=4\log N\), and fixed real uniform mass in the original cap. This extends the independently audited one-link cofactor excision. No sign or score claim.

## Conditional trace class

Fix a nonempty set \(S\) of \(k\) original gauge coordinates; all other links are spectators. No spatial separation of the chosen links is required. Use \(U\in (S^3)^k\), normalized product Haar \(\sigma_S\), the exact original Wilson weight \(w(U)\) with spectators held fixed, and the original signed vacuum Pfaffian \(p(U)\). Let \(\mathcal V_{D,S}\) be the real polynomials restricted to this product of spheres with degree at most \(D=16\) in every individual quaternion separately.

Every grouped source row used in \(P,\widehat W,\widehat\delta\), including the uniform-mass derivative of each, belongs to the complexification of this space. The reason is a coordinate-by-coordinate exterior expansion: one Wilson link changes two rank-six incident hop blocks, so the skew change has at most six wedge pairs and degree at most twelve in that quaternion, incl. all four-deletion minors. Its two source leaves add at most four degrees. This argument with the other active links treated as variables gives a tensor-polynomial restriction, not a claim of total degree sixteen on the entire block. For instance, first factor out other link variables and at each step take the sphere polynomial projection to degree sixteen in one link. Each such projection fixes the row, and the product of the projections fixes it because they act on distinct coordinates. The original centered divergence \(s_i\) implements the full Ward insertion after the exact Ward identity, without dropping any contact. Both independent histories and the additional histories in the differentiated quotient are treated separately.

With spectators other than a selected \(e\) held fixed, \(p\) is even in \(U_e\) (fermions see its adjoint representation only), and its one-link degree is at most twelve. As proved in the one-link note, the relative sublevel set
\[
 E_e=\{U:|p(U)|\le\epsilon\sup_{v\in S^3}|p(U_{\ne e},v)|\}
\]
has one-link Haar measure at most \(C\epsilon^{1/12}\). Null fibers are harmless here even after conditioning on the external block spectators: for each mass the original Pfaffian is real-analytic and nonzero at the all-identity AP field, so its total Haar zero set is null. Fubini in each coordinate and in the whole block shows that for almost every choice of the external spectators each exceptional all-zero active fiber is null in the other active links. They can be included in \(E_e\). If an entire conditional block identically vanishes, keep the unmodified block on this exceptional null set; this preserves all derivative rows as well.

## Uniform norm loss for the union

The important point is to estimate the bad functional in **weighted \(L^1\) of each actual grouped observable**, not to bound the tensor projection kernel. For every real \(f\in\mathcal V_{D,S}\) and frozen other coordinates,
\[
 \int_{E_e} w |f|\, d\sigma_e
 \ \le C_D(1+\beta_N)^{3/2} \epsilon^{1/12}\int w|f|\,d\sigma_e. \tag{1}
\]
Proof: at a maximum \(u_*\) of \(w_e|f|\) on the one-link fiber, use a stereographic radius \(r=[96\sqrt{1+\beta_N}]^{-1}\). The exact conditional Wilson weight is proportional to \(e^{h\cdot u}\), \(\|h\|\le6\beta_N\), even if other chosen links share those plaquettes. On the tangent half-ball \(h_{\rm tan}\cdot y\ge0\) in stereographic coordinates,
\[
 h\cdot(u(y)-u_*)=\frac{2[h_{\rm tan}\cdot y-(h\cdot u_*)|y|^2]}{1+|y|^2}\ge-12\beta_N|y|^2.
\]
Thus the weight is bounded below by \(e^{-1}\) times its value at the maximizer (which need not be a weight maximizer). The rescaled degree-\(D\) numerator has degree at most \(2D\). A fixed rotated half-ball has nonempty interior, so finite-dimensional \(L^1(B_1^+)\)-to-origin evaluation gives \(\max w_e|f|\le C_D r^{-3}\int w_e|f|\); the stereographic denominator and Jacobian are bounded. If \(h_{\rm tan}=0\), use any half-ball. Multiply this supremum by the one-link Haar measure of \(E_e\). No maximum over other active coordinates is taken.

Integrate (1) against the other active links, and sum for \(E=\bigcup_{e\in S}E_e\), \(G=E^c\):
\[
 \int_E w|f|\,d\sigma_S
   \le\eta\,\int_{(S^3)^k}w|f|\,d\sigma_S,\qquad
 \eta=C_D k(1+\beta_N)^{3/2}\epsilon^{1/12}. \tag{2}
\]
There is neither an exponential-in-\(k\) reproducing-kernel loss nor a replacement of the signed measure by an absolute-Pf reference. The proof of (2) does not require that the full Wilson block weight factorizes. It also works with no spectator links at all and with \(k=4N^4\); the sharper statement for subvolume \(k\) keeps the actual power of \(k\).

## Exact positive correction

Suppose \(0<\eta<1/5\). Let \(L_E(f)=\int_E wf\), \(\|f\|_{1,G}=\int_Gw|f|\), and \(a=\eta/(1-\eta)\). Directly from (2),
\[
 |L_E(f)|\le a\|f\|_{1,G}.
\]
The norm is nondegenerate on \(\mathcal V_{D,S}\) by (2) and full Haar real analyticity. An abstract norm-preserving Hahn–Banach extension to \(L^1(G,w)\) thus gives a correction \(h\in L^\infty(G,w)\), \(\|h\|_\infty\le a\), with all the required moments. The following canonical version also ensures measurability and covariance when outside spectators vary. Set \(b=2a<1/2\) and define on the finite-dimensional **real** space \(\mathcal V_{D,S}\)
\[
 \Psi(q)=b\int_G w\log\cosh q\,d\sigma_S-L_E(q).
\]
The pointwise bound \(\log\cosh q\ge |q|-\log2\) gives coercivity \(\Psi(q)\ge(b-a)\|q\|_{1,G}-b\log2\,\int_G w\). The norm equivalence is only used for existence at fixed \(N,S\), not for a uniform quantitative error. The Hessian in any nonzero direction \(f\) is \(b\int_G w\,f^2\operatorname{sech}^2 q>0\), since \(\|f\|_{1,G}>0\). Hence there is a unique minimizer \(q_*\). Its stationary equation supplies
\[
 \int_{(S^3)^k}w f\,d\sigma_S
 =\int_G w[1+b\tanh q_*]f\,d\sigma_S,\quad
 \sup_G |b\tanh q_*|\le b. \tag{3}
\]
Linearity extends to complex rows. The coefficient vector \(q_*\) is a measurable function of the spectator fields: the cost at each rational coefficient vector is measurable by ordinary finite-product integration, and the first enumerated coefficient vector within \(1/j\) of the infimum over the rational vectors converges to \(q_*\), by coercivity and uniqueness. Gauge covariance follows because all sets, weights and the real polynomial restriction space are covariant under external gauge transformations acting by left/right quaternion rotations, and the minimizer is unique. Infima over original \(S^3\) fibers in the definition of \(E_e\) are continuous maxima of continuous functions on a fixed compact set.

For
\[
  \epsilon_{N,k}=[k(1+\beta_N)^{11/2}]^{-12},
\]
one has \(\eta=O((1+\beta_N)^{-4})\) with a constant independent of \(N,k\). Thus for all sufficiently large physical \(N\) the correcting density on the retained joint region is positive and uniformly \(1+O((\log N)^{-4})\). In a subvolume \(k=N^\nu\), \(0\le\nu<4\), the relative cutoff is polynomial \(N^{-12\nu}\) times \((1+\beta_N)^{-66}\), rather than exponential in the number of projected links. Even for all \(k=4N^4\) links it is \(4^{-12}N^{-48}(1+\beta_N)^{-66}\). One may lower it using the explicit finite degree constant to obtain positivity at any given finite \(N\).

The result preserves the actual grouped observables under conditioning on the unselected links, then after exact averaging and separately for each independent history. No derivative of the correction or mask is taken: base mass derivative rows are preserved as separate polynomial observables at the fixed base mass, including at \(m=-\alpha/\log N\). This guarantees preservation at the exact physical \(P\), \(\widehat W\), \(\widehat\delta\) scales, not an additive estimate measured against another partition. The correction itself is not assumed to be polynomial in other coordinates and is not used in a sequential correction.

## Signed-current consequence and limits

For real signed \(f\in\mathcal V_{D,S}\), if \(f\) has fixed nonnegative sign on the retained region, then in each conditional block \(\int wf\ge0\), and the sign is strict whenever \(f>0\) on a positive-measure retained set. More quantitatively, if on \(G\) one has a pointwise comparison \(f\ge Lg\) with \(g\) another grouped real row and real scalar \(L\) independent of the active coordinates, then the same integrated comparison follows exactly from (3). The same holds for tensor products across independent histories at separately held fixed external spectators. This transfer remains valid with a common real signed \(g\); only the pointwise comparison must actually be proved.

In particular all exact Pf zeros are excluded from the all-link retained set, but the threshold in each coordinate is relative to that coordinate's own spectator-dependent supremum. Even dominance over each one-link variation does not force an absolute many-link magnitude: the model \(p(x,y)=a+xy\) at \(x=y=0\) has both conditional maxima equal to \(a>0\), which can be arbitrarily small while the joint maximum is order one. Thus (3) is not an absolute singular-value gap, an inverse expansion, a pointwise estimate for the physical signed-current comparison just stated, or a bracket. No global sign or determinant margin follows here.

Inputs: positive_cofactor_collar.md, original RC PR #75 at 437bce05fdfb2d49052d14d78b1ffa0555028145, full Ward–Sigma PR #238 at d2523fc3f19e31023578dde473d782831036443c, and exact complete two-history readouts. The rational verifier is an interacting two-active-coordinate/Wilson-weight surrogate with a non-product relative collar; it uses a separate Gram correction that is bounded on this fixture, not a rational computation of the analytic tanh minimizer, and is not an actual physical endpoint integration.
