# Event-local square-root refresh with linear mixed Hellinger cost

This supplies a different route to the native four-column probability bound, for the **positive physical anchor law** or the original absolute marked law, not for transferring a signed spectral mean. The square root is used only to estimate an event, with no division by the raw mark. The result avoids the global total-variation square-root loss and has only one refresh count per mixed squared energy.

Let \(p\) be the genuine product reference at a fixed exterior and cap labels after the actual hard one-link absorption. Write the positive literal density \(w=h v\), \(h>0\) the centered hard factor and \(v\ge0\) the remaining original weights (use the literal absolute residual if needed). Let \(a=\sqrt h\), \(u=\sqrt v\), \(Z=\|a u\|_2^2\). For each good coordinate in column \(c\), assume the actual coordinate log-oscillation of \(h\) is \(\eta_c\). As before \(T_c\) refreshes exactly \(K_c\) uniformly chosen links out of \(n_c\), \(R_c=I-T_c\), \(Q_i=I-P_i\), where \(P_i\) is conditional expectation. Choose labels and eligible sites from observable exterior data before any moves. Write \(R_J=\prod_{c\in J}R_c\), \(D_J=\sum_{c\in J}K_c\eta_c\), and
\[
 E_J=\left(\prod_{c\in J}\frac{K_c}{n_c}\right)
      \sum_{(i_c)_{c\in J}}\left\|a\prod_{c\in J}Q_{i_c}u\right\|_2^2 .
\]

## A mixed weighted square estimate uses only one factor of each \(K_c\)

Fix the selected sets \(S_c\) and put \(U=\bigcup_{c\in J} S_c\). Conditional on the other coordinates, the osc of \(\log h\) on the genuine selected product is at most \(D_J\), by changing each coordinate once. Let \(P_{S_c}=\prod_{i\in S_c}P_i\). In the conditional *unweighted* space, each \(I-P_{S_c}\) is an orthogonal projection and is dominated as an operator by \(\sum_{i\in S_c}Q_i\). Indeed these are diagonal on the product ANOVA decomposition and the indicator of at least one active coordinate is bounded by the active count. Multiplying across disjoint columns preserves this positive ordering because the operators commute. The resulting inequality is
\[
 \left\|\prod_{c\in J}(I-P_{S_c})u\right\|_{2,U}^2
 \le\sum_{(i_c)\in\prod S_c}\left\|\prod_{c\in J}Q_{i_c}u\right\|_{2,U}^2 .
\]
Multiply the left side by the conditional supremum of \(h\) and price each term on the right by the infimum of \(h\) (or essential extrema). Their ratio is at most \(e^{D_J}\). Integrate the unchanged coordinates. On averaging the independent selected sets, Jensen and the probability \(K_c/n_c\) for each designated site now give
\[
               \|aR_Ju\|_2^2\le e^{D_J}E_J. \tag{1}
\]
No correlation or smallness assumption for the original source is hidden in this estimate.

For the commutator expand \(R_J\) into its \(T_S\) terms. Under each joint refresh, the two endpoints \(x,y\) both have marginal \(p\), and \(|a(y)-a(x)|\le(e^{D_J/2}-1)a(y)\). Conditional Jensen gives \(\|T_S(au)-aT_Su\|_2\le(e^{D_J/2}-1)\sqrt Z\). Hence for \(J\ne\varnothing\),
\[
   \|R_J(au)\|_2\le e^{D_J/2}\sqrt{E_J}
                +(2^{|J|}-1)(e^{D_J/2}-1)\sqrt Z. \tag{2}
\]

## Use only conditional event smoothing

For the original column-resonance event \(A\), suppose the actual refresh satisfies \(\|T_S1_A\|_\infty\le(Cd)^{|S|}\) for every subset \(S\). This is the one-thermal-time result for a product of genuine full-column slab indicators; for a different reader verify the same partial smoothing or a product cover. Expand \(au=\prod_c(T_c+R_c)(au)\). Jensen and self-adjointness, holding the other columns fixed, give
\[
 \|1_A T_{J^c}R_J(au)\|_2^2
  \le \int (T_{J^c}1_A)|R_J(au)|^2\,dp
  \le (Cd)^{k-|J|}\|R_J(au)\|_2^2 .
\]
Minkowski and (2) yield the desired conditional bound
\[
 \sqrt{\mathbb P_w(A)}
 \le (Cd)^{k/2}+\sum_{\varnothing\ne J\subseteq[k]}
 (Cd)^{(k-|J|)/2}\left[
       e^{D_J/2}\sqrt{E_J/Z}
       +(2^{|J|}-1)(e^{D_J/2}-1)\right].
\]
The \(Z=0\) exteriors have zero physical mass. Equivalently, for fixed \(k\), square and use Cauchy over the finitely many terms: the resulting probability uses **linear** \(E_J/Z\), and hard commutator cost \((e^{D_J/2}-1)^2\). On \(k=4\), \(K_c\asymp\beta\), \(d\asymp\beta^{-1/2}\), it suffices that the genuine hard-weighted per-tuple mixed squared norm is \(O(\beta^{-3|J|/2})\), on the original exterior average in the squared estimate. For the hard terms it suffices that \(D_J=O(d^{|J|/2})\), e.g. \(\max_c K_c\eta_c=O(d^2)\) uniformly. These are weaker probability suppliers than transferring an \(O(d^4)\) global TV error. The original mixed shell/anchor/soft Hellinger energies and bad exterior budget are still unproved; the theorem keeps the original positive denominator on integrating exteriors and does not control a signed Ward response.

Replay: 360 exact nonuniform product checks of the weighted ANOVA bound, hard square-root commutator and conditional event Cauchy inequality. These are algebra fixtures, not physical source energy estimates.


## Usable weak-derivative criterion, without assigning Fisher regularity to raw nodes

If the actual smooth split cap references admit the uniform one-link Poincaré bound \(C\rho_c^2\) (e.g. a fixed sufficient Poincaré bump in scaled coordinates, with uniformly bounded tilt), apply it conditionally in each coordinate. For \(I=(i_c)_{c\in J}\), let \(X_I\) denote the tensor of all ordered products using one true rotational derivative in each marked link. Iterating the scalar variance inequality gives \(\|\prod_{i\in I}Q_i u\|_{2,I}^2\le C^{|J|}\prod_{c\in J}\rho_c^2\int |X_Iu|^2 dp_I\), whenever the indicated weak derivatives exist; derivatives on disjoint links commute with other links' conditional projections. The same conditional supremum/infimum comparison for \(h\) gives
\[
 \left\|a\prod_{i\in I}Q_i u\right\|_2^2
 \le e^{\sum_{c\in J}\eta_c} C^{|J|}
        \prod_{c\in J}\rho_c^2\int h|X_Iu|^2\,dp .
\]
At the genuine thermal radius \(\rho_c\asymp\beta^{-1/2}\), the remaining desired average relative mixed derivative energy for each tuple is \(O(\beta^{-|J|/2})\), not the corresponding control of the entire shell law in TV.

That derivative supplier is optional and must not assume away zeros. For example a true simple real sign node has square root locally comparable to \(\sqrt{|t|}\); its ordinary \(L^2\) derivative is divergent across the node. The finite mixed-refresh theorem above is unaffected. For the first difference there is the direct same-reference inequality
\[
 \|Q_i \sqrt v\|_2^2=\tfrac12\mathbb E|\sqrt{v(x)}-\sqrt{v(x^{(i)})}|^2
 \le\tfrac12\mathbb E|v(x)-v(x^{(i)})|.
\]
For higher differences, a justified regularization can also be used: for a genuine smooth real raw scalar \(n\) with \(u=\sqrt{|n|}\), put \(u_\epsilon=(n^2+\epsilon^2)^{1/4}\); then \(|u-u_\epsilon|^2\le \epsilon\) pointwise. Conditional weighted ANOVA bounds the error norm for each mixed projection by \(e^{\sum_{c\in J}\eta_c/2}\sqrt{\epsilon\int h\,dp}\), without replacing \(Z\) in the final estimate. A usable choice of \(\epsilon\) must still pay that error in original units. Hard/source nodes and mixed derivatives are not presumed controlled by the comparison bump itself.
