# R163: exact block-local transport cannot compare the three matched Wilson and Maxwell exteriors

D06 Issue #300 / evidence PR #303, original Wilson–Majorana, Renko6626. Native Dot Astra fiber_coupling163, author. Exact branch input 3fc82f91f059173cc1fcc51cd60450feedb2cc88; unchanged acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Same strict inner negative mass, even equal all-AP torus, even N≥4. Inputs: R154 mask_gap_review154.md 6f163c716e4761f1edce4de00e525286f8649507 (four-color construction); R134 collective134.md 97ad7d945335f44be0571344c4142ff9559f9e96 §3 (strict positive clipped law); R162 shared_tree_masks162.md f94a4b86077f7fdfcfa5b3c94702811c4bdc9fa0 §§1–2. Here conditional Wilson means the actual normalized **positive** R134 representative used by R162, not an originally signed conditional Pfaffian.

**Result.** Fix any R162 common spanning-tree chart for three trimmed masks. There cannot be a probability-space isomorphism from the positive Wilson–Majorana law to the free Maxwell comparison law which sends **each** corresponding exterior sigma-field onto the other. A stronger fiberwise statement even prohibits noninvertible randomized transport with independent block randomness conditional on an exactly paired common held fiber. This rules out an exact commuting deterministic conjugacy and the indicated conditional product-kernel recipe, not approximate or energy-weighted comparison and not D06. In particular, no estimate of the remaining true neutral scalar is derived here.

## 1. Product chart and three intersections

Use the true based tree-\(\mathcal T\) gauge in R162. The common held block H consists of all non-tree stored links not updated in any of the three trimmed masks, in tree-zero principal-log coordinates (except null antipodes). This block includes the retained information determining all four chosen unwrapped periods, from held winding cycles. Denote the three disjoint active sets of principal logs by \(X_1,X_2,X_3\). The exterior fields are \(\mathscr F_i=\sigma(H,(X_j)_{j\ne i})\). The free Gaussian has exactly this block decomposition in its noncompact tree-zero primitive, with periods fixed or independently labeled. It is convenient to include periods in H without duplicating them as extra active variables.

For the Wilson law, the tree-gauge reference on non-tree group elements is the product of Haar laws: take the raw tree links as auxiliary variables, and conjugate each non-tree link on the left and right by the transports depending on those tree links. These transformations preserve the independent Haar distributions in the non-tree variables. Since the smooth positive density \(e^{-\beta E_W+F}\) of R134 is gauge invariant, its value in this chart does not depend on the auxiliary tree links. At fixed N,m its global log oscillation \(L\) is finite by continuity and compactness. Thus for every H the positive law of active blocks has conditional density \(f_H\) with respect to the product of their Haar laws (or equivalently their principal-log pushforwards), with
\[
 e^{-L}\le f_H\le e^{L}.
\]
This estimate is not uniform as \(N\to\infty\). Only finite boundedness is needed below.

For the Maxwell law, use the exact-curl/period chart of R162, keeping the curl Gaussian, and use its linear tree-zero primitive. If all four period values are held fixed, H lives on an affine slice; this places no condition on any active variable, since all period cycles are wholly held. Conditional on H, all three active blocks have full-dimensional nondegenerate densities with respect to their product Lebesgue laws; the proof of positive active precision is in §3. Thus both full laws are equivalent to a product consisting of their own H law and three full-support active reference block laws. Independence under such a reference and Fubini imply that, with completions,
\[
  \bigcap_{i=1}^3\mathscr F_i=\sigma(H),\qquad
  \bigcap_{j\ne i}\mathscr F_j=\sigma(H,X_i).
\]
For instance, compare two versions of an indicator in the second intersection, \(u(h,x_i,x_j)=v(h,x_i,x_k)\); at almost every \((h,x_i)\) the two are equal for product almost every pair \((x_j,x_k)\), so both are constant there almost everywhere. The triple intersection follows by one more identical integration. Equivalence to a reference product lets one use exactly this argument for both interacting laws.

If an invertible transport of the complete laws maps the three exterior fields onto their counterparts, it preserves these intersections in both directions. The target H is therefore a function of source H with a measurable a.e. inverse, and in each paired fiber the target \(X'_i\) is a function only of \((H,X_i)\). This is an immediate corollary of the one-way obstruction below; no differentiability of the isomorphism is used. If a deterministic correspondence only pulls back each target exterior into its source exterior, there need not be a reverse correspondence on H; therefore the isomorphism conclusion cannot be applied to it without an explicit no-mixing assumption.

## 2. Conditional product kernels preserve bounded dependence

More generally, fix paired source and target values \(h,h'\), and suppose that the target conditional joint law is the pushforward of the source conditional joint law by
\[
  K_1(h,x_1;\,dy_1)K_2(h,x_2;\,dy_2)K_3(h,x_3;\,dy_3).
\]
Equivalently one may suppose the transport maps the common held label via a measurable a.e. bijection \(h\mapsto h'\) and uses these independent kernels within each corresponding pair of fibers. Matching conditional laws one fiber at a time is the hypothesis; averaging over hidden source H's with the same target H is not covered. Deterministic maps are allowed and need not be invertible in an active block.

Write \(\rho=\bigotimes_i\rho_i\) for the source reference and \(m_0\rho\le\nu\le M_0\rho\). Product kernels take \(\rho\) precisely to \(\rho'=\bigotimes_i\rho_i'\), so on all measurable sets
\[
  m_0\rho'\le\nu'\le M_0\rho'.
\]
Marginalizing gives the same comparisons for the three marginals \(\nu_i'\) and \(\rho_i'\). Consequently the target dependence density obeys
\[
  m_0/M_0^3\le
  \frac{d\nu'}{d(\bigotimes_i\nu_i')}\le M_0/m_0^3 .
\]
This follows by multiplying the three marginal densities and dividing; the bounds are finite and positive. This obstruction is intrinsically fiberwise: a hidden H mixture of independent conditional product Gaussians can create Gaussian correlations (e.g. \(Y_i=\sqrt r\,Z+\sqrt{1-r}\,\varepsilon_i\), with previously unobserved common independent standard \(Z\)). Thus independent block noise and no hidden H mixing are essential.

## 3. In every fixed R162 chart the free conditional law has unbounded dependence

For one Lie color, at fixed H the Gaussian exact curl law pulled back to tree-zero active coordinates \(y\) has density proportional to
\[
  \exp\{-c\|d_1(P_E y+w_h)\|^2\},\qquad c>0 .
\]
Here \(E\) is the union of the three trimmed active masks; \(w_h\) has the held coordinate values and zero active part. The Jacobian of this change of linear variables is constant even after conditioning, since the Gaussian measure of the curl plus fixed/deterministic period affine space has a complete linear chart. All three Lie colors simply give the corresponding multiple of the same precision. The active precision matrix \(Q=2c\,P_E^*d_1^*d_1P_E\) is positive definite: a zero-curl primitive supported in E vanishes along all four wholly held period cycles, hence is a gradient; since it already vanishes on the spanning tree it is identically zero.

Each positive stored bridge touches at most six plaquettes. The \(N^3-1\) protected bridges can spoil at most \(6(N^3-1)<6N^4\) plaquettes. On any unaffected plaquette one edge is of each of the four original colors, by R154. Therefore each of the three trimmed active colors still has an edge of that face. Any pair of distinct such edges of the face lies in no other common face on the even torus \(N\ge 4\): an adjacent perpendicular pair determines that elementary square, and an opposite parallel pair must be precisely one transverse lattice step apart, with the reverse step distinct for \(N\ge4\). Their oriented column inner product in \(d_1\) is \(\pm1\); it cannot cancel. Thus \(Q_{ij}\ne0\) for every pair of distinct active blocks, and the fixed-H Gaussian is not a product. This is true for every protected bridge tree/fixed held color, independent of H and of the actual mean in that fiber.

Let \(\Sigma=Q^{-1}\) and \(\Sigma_0\) be the block-diagonal matrix of its three marginal covariance matrices. The conditional product of the Gaussian's marginals has the same joint mean \(\mu\) as the Gaussian. Whiten by \(z=\Sigma_0^{-1/2}(y-\mu)\) and put \(C=\Sigma_0^{-1/2}\Sigma\Sigma_0^{-1/2}\). Its diagonal blocks are identity, so \(\operatorname{tr}C=\dim C\). Since \(\Sigma\) is not block diagonal, \(C\ne I\), hence there is an eigenvalue above and below 1. The log density relative to the product marginals is
\[
 -\tfrac12\log\det C-\tfrac12 z^{T}(C^{-1}-I)z .
\]
It tends to \(+\infty\) along one eigenline and \(-\infty\) along another; by continuity and full support both essential bounds are infinite in log (respectively \(+\infty\) and \(-\infty\)). This contradicts §2. Alternatively, holding the third active block fixed and varying two blocks, a four-point log cross-ratio is \(-(y_i-y_i')^TQ_{ij}(y_j-y_j')\); the Wilson bounded ratio cannot be removed by invertible per-block coordinate changes.

## Scope and consequence for R162

This no-exact result uses actual strictly positive compact Wilson law and the literal R162 Maxwell reference, not an abstract invented Wilson countermodel. It says nothing about conditional operators \(T_\gamma\) that are not invertible deterministic transports, kernels fragmenting a block and using common noise, hidden held-label mixtures, signed angular cancellation, or approximately satisfying the R162 source-weighted norm and energy criteria. In particular, the Wilson log-oscillation bound grows with volume, whereas the Gaussian unboundedness relies on large tails; these bounds give no physically useful lower bound on approximate energy leakage. The next estimate is still the actual original neutral retained scalar or its physically weighted angular response, not a new acceptance obstruction. No route, ledger, score, or G change.

Verification: companion Python checks exact F4-colored small even tori, valid protected bridges and mixed Maxwell precision entries, plus finite product-density domination and a rational cross-difference. Lean companion formalizes finite scalar and count statements only, not the probability disintegration or compact/Maxwell transport theorem.
