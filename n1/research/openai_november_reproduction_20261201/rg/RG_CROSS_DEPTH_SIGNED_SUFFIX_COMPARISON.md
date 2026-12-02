# Cross-depth comparison on aligned retained suffix laws

Align two actual positive retained path laws \(P_1,P_2\) on a common physical suffix space, with the same clocks and blocking maps at the shared levels. Put \(\Lambda=(P_1+P_2)/2\). Let \(v_i,a_{i,\xi}\) be densities of the vacuum and standardized signed marked pushforwards against \(\Lambda\). These can be obtained by integrating the actual fine signed likelihood and marks conditional on each depth's own entire retained path. For
\[
 X=|v_1-1|+|v_2-1|+\sup_\xi|a_{1,\xi}-a_{2,\xi}|,\quad \mathbb E_\Lambda X\le\eta ,
\]
the single reverse martingale \(E_\Lambda[X\mid\mathcal F_j]\) over common suffixes gives one exception of probability at most \(\eta/\lambda\) for all depths shared. Off that event both conditional vacuum densities \(V_i\ge1-\lambda\). With \(A_i\) the conditional marked densities, one has
\[
 |A_1/V_1-A_2/V_2|
 \le\lambda\max(1,|A_2/V_2|)/(1-\lambda)
\]
using the sum in \(X\). A bounded comparator and the corresponding intrinsic conditional error bound control the last factor. The conditional ratios equal the original depth-specific signed readers by restriction and disintegration, rather than by conditioning on both copies of an arbitrary coupling.

For any coupling of the original positive paths, let \(p\) be the probability that aligned suffixes differ and \(e\) the mean supremum disagreement of comparator marks on agreement. If both comparator marks have modulus at most one, and \(\varepsilon_i\) bounds the within-depth vacuum plus standardized marked \(L^1\) errors, the vacuum differences pay at most their intrinsic errors plus \(2p\). For the marks, agreement pays \(e\), disagreement pays \(2p\), and intrinsic errors pay their own sums; projection cannot increase the supremum total variation. In particular \(\eta\le2(\varepsilon_1+\varepsilon_2)+e+4p\). Conditional transition Hellinger costs \(h_j^2\) along shared path variables give squared path Hellinger cost at most \(\sum_j h_j^2\), via successive integration of the conditional affinity. Thus a maximal coupling can take \(p\le\sqrt{2\sum_j h_j^2}\) under \(H^2=1-\text{affinity}\), if the physical common path and these native costs are available.

Identical unconditional mark and path laws do not suffice: on a fair retained sign \(S\), the marks \(S,-S\) have identical marginal laws and opposite conditional readings. Conditioning on both coupled paths can also change each depth's own conditional marks, even with correct marginals. Apply the bound separately to the original independent Ward histories and keep their two signed denominators. Neither an actual native cross-depth coupling nor the final determinant-relative bound is given by the same-history angular estimate alone.
