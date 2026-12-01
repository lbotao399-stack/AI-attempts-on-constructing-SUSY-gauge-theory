# Locality of every fixed source degree in the first October conditional step

Use the actual tagged bare [October conditional gauge law](october_identity_covariance.md) in the [proved curved domain](october_curved_covariance.md) \(\delta\le\min(\delta_0,g)\), with the exact centered fermion pin, all fine gluino sources and all retained coarse Majorana variables. This is a fixed-degree bound. The locality exponent and combinatorial constant below depend on that degree.

Write \(\zeta\) for the ordered list of retained Grassmann variables and original fine Grassmann source tags, with their original normalization. After the exact fine Grassmann integration, the positive-body-normalized conditional output is
\[
 \mathcal Z(\zeta)=
     \mathbb E_{\nu_{V,m,g}}\exp\!\left(\tfrac12\zeta^T K_U\zeta\right).
\]
Here \(K_U\) is the full exact skew quadratic kernel, including the pure retained block, the original fine-source contact and the mixed fine/retained source block in the [W5 source identity][w5]. The expectation has the complete bare pin Pfaffian and the normalized tagged gauge factor. Its scalar term is one. No comparison to a different gauge law enters. Let \(C_I=[\zeta_I]\log\mathcal Z\), and use fine graph distance between anchors of the \(2n\) distinct variables of \(I\). A coarse variable is anchored at the root of its cell. If their diameter is \(D_I\), then for \(n\ge1\)
\[
 |C_I|\le A_n\exp\bigl(-cD_I/(2n-1)\bigr).
 \tag{1}
\]
Here \(c>0\) is independent of the degree and volume, and \(A_n\) depends on the degree and fixed block parameters. In particular each fixed-degree coefficient family is absolutely summable around a specified anchor, uniformly in the lattice size. Odd coefficients vanish.

## Proof

The exact inverse \(G=(D_W(m)+aQ^\dagger Q)^{-1}\) has a uniform positive real gap in the bare compact domain. Each entry of \(K_U\) is a finite sum of an identity term or a term involving \(G\) with finite-range multipliers on its endpoints, including \(Q\) where appropriate. An operator-norm convergent geometric expansion for \(G\) has a fixed exponential bound on the norm of its \(k\)-th term, and range at most a fixed constant times \(k+1\). Thus every entry \(K_{ij}(U)\) has absolute bound \(C e^{-c_0 d(i,j)}\). Its truncation \(K_{ij}^{(R)}\) is determined by link variables in a ball of radius \(R\), measured from \(i\), and satisfies
\[
 \|K_{ij}^{(R)}\|_\infty\le C,\qquad
 \|K_{ij}-K_{ij}^{(R)}\|_\infty\le C e^{-c_0 R}.
 \tag{2}
\]
Allowing for endpoint multipliers changes only the fixed constants. These are pointwise estimates before the gauge integration and hold across compact rough configurations. If a short radius precludes even the lowest atom, set the truncation to zero and enlarge the constant for those radii.

The Grassmann logarithm has the ordinary classical cumulant expansion applied to its commuting even monomials. Each coefficient \(C_I\) is the sum over all pairings of \(I\), with their Grassmann signs, of a joint cumulant of the \(n\) entries \(K_{ij}\) in that pairing. To see the combinatorial normalization, expand \(\log \mathbb E e^Y=\sum_{n\ge1}\operatorname{cum}_n(Y)/n!\) for \(Y=\sum_{i<j}\zeta_i\zeta_jK_{ij}\). All powers are finite, each ordered collection of \(n\) disjoint pairs appears once, and the \(n!\) orders of the pairs have the same sign.

Choose a minimum spanning tree on the \(2n\) source anchors with their torus distances as edge weights, allowing coincident anchors. For \(D_I>0\), one of its edges has length \(r\ge D_I/(2n-1)\), since a path in the tree between any two anchors has at most \(2n-1\) edges. Removing an edge of maximum length splits the anchors into two sets at distance at least \(r\). If a shorter edge crossed that cut, replacing the removed edge would decrease the total tree length. If some pair in the pairing crosses the cut, that entry costs \(e^{-c_0 r}\) in every term of the moment–cumulant formula, by (2). The remaining factors have constant bounds, so the desired result is immediate for this pairing.

Otherwise each pair lies entirely on one side and both sides have at least one pair. In every moment replace each \(K_{ij}\) by its truncation at radius \(R=\lfloor r/4\rfloor\) around \(i\). The total error in the difference of any moment, with all other factors bounded, is at most \(n C^n e^{-c_0 R}\). Each product of truncated variables from one side depends on at most \(C n(1+R)^4\) link cells. The supports of the two sides are at distance at least \(r/2\), in fine units up to a fixed scale factor. The actual pair covariance bound applied to these bounded products compares every such moment with the product of its two side moments, with error at most
\[
 C^n n^2 (1+R)^8 e^{-c_1r/2}.
\]
If a moment has variables on only one side there is no error. In the moment–cumulant formula, telescope each product of moments to the moments obtained from two independent copies of the original law, one for each side. The cumulant for that product law vanishes because the formal joint log moment series is the sum of the two side log series. The polynomial in \(R\) is absorbed by decreasing the exponential exponent. This proves the pairing estimate with a constant depending only on \(n\), including the trivial \(D_I=0\) case and bounded short values of \(r\). Summing the \((2n-1)!!\) pairings proves (1).

For rooted summability, the other \(2n-1\) anchors in a ball of radius \(D\) about the fixed anchor have at most \(C^{2n-1}(1+D)^{4(2n-1)}\) choices, including a fixed finite multiplicity of spin, color and source types per site. Summing (1) over this shell bound gives a volume-independent answer for each \(n\). The diameter rate degrades with \(n\), and this argument gives no common analytic-radius bound on the full output. It also leaves physical source rescalings, later interacting kernels and the complete next-input theorem open.

Run python3 -I -B verify_october_fixed_degrees.py for 254 exact ordered Grassmann coefficients through degree eight and the cancellation of 113 mixed-support coefficients on an independent product fixture. The replay checks the signed pairing identity, while (1) follows from the compact-law proof.

[w5]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/october_route_20261125/w5_soul_step/fermion/connected_majorana_log.md
