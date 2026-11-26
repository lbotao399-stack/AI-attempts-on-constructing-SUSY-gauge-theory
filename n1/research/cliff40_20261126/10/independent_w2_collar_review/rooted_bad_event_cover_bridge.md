# From a rooted connected marked bound to the W5 cover price

Conditional comparison, not a physical-supplier estimate. In [W5 Eq. (17)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8014eea95b68db9e201be6f1b2e8929e86e68a15/n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md#L242-L258), set \(\tau=a+\delta\), \(M=(2B+1)^4\), and use the original supports, conflict relation and complete norm. The needed rooted aggregate is \(\gamma=\sup_x\sum_{i:x\in X_i}b_i e^{\tau C_i}\); the separate test is \(4M\gamma/\delta\le q<1\).

## A sufficient explicit summation interface

This is one convenient sufficient interface, not a change in the formal grammar. Suppose each complete connected coefficient has a multiset of n primitive vertices. The rooted weighted sum must admit a representation/upper bound by the **normalized** ordered-list sum with factor 1/n!: nonnegative tree lifts may overcount the original coefficients, but may not create artificial factorial savings. Let v run over primitive labels, \(u(v)\ge0\), with vertex covers of cost c(v). An edge between v,w uses a certified connector of cost l(v,w). The lifted complete activity cover (including contact, endpoint, forced and other restored labels) must satisfy \(C_i\le\sum_v c(v)+\sum_e l(e)\). Price those contributions in

    U(v)=u(v)e^{τ c(v)},     K(v,w)=k(v,w)e^{τ l(v,w)}.

Assume the normalized complete coefficient majorant has at most a product factor \(\prod_j u(v_j)\) times the tree sum of \(\prod_e k(v,w)\), with the indicated label summation convention. The root test is subtle: if x belongs to a connector or another restored label, one must bound its incidences too. For the following formula assume the lift has a vertex owning any possible root hit after all such labels are restored, with incidence J_x(v)∈{0,1}; for edge-root hits not allocated this way a separate rooted edge estimate is required. Set

    A₀=sup_x Σ_v J_x(v)U(v),       h=sup_v Σ_w K(v,w) U(w).

For each n, union bound over the owning vertex produces n/n!=1/(n−1)!; then leaf-to-root summation produces A₀ h^(n−1) for each fixed labeled tree. There are n^(n−2) labeled trees for n≥2 (the n=1 term is A₀). Since n^(n−2)/(n−1)!=n^(n−1)/n!≤e^(n−1), for example by the integral lower bound on log(n!), the resulting contribution is

    γ_bad ≤ A₀ Σ_{n≥1}(e h)^(n−1) = A₀/(1−e h),   if e h<1.

Thus \(4M(\gamma_{\rm other}+ A_0/(1-e h))/\delta\le q<1\) is an explicit sufficient W5 threshold where the two upper bounds really cover the full original chart. Additional mark Taylor factors may be absorbed vertexwise only when their **normalized** coefficients have an exponential per-vertex cost; an uncanceled n! here would invalidate this series bound. Analyticity in a bounded total mark budget gives factorial-controlled directional derivatives, not spatial tree factors or correct label multiplicities. Likewise, a tree bound with decay but without summability after connector pricing does not suffice.

## Minimal-order rooted counterexample under a strictly positive law

Take n distant primitive supports with indicators I_v. First choose a fair latent sign Y∈{−1,+1}; conditional on Y, independently sample each I_v with mean p+εY, p=1/8 and ε=1/16. Every Boolean configuration has positive unconditional mass. Each one-block conditional-law expectation in the sense of the single original law is p; one may make it still smaller by keeping ε=p/2. But for v≠w, \(\operatorname{cum}(I_v,I_w)=\epsilon^2=1/256\) at **any** distance. Exact first nontrivial rooted failure is already order 2: for a fixed root v and N−1 distant other vertices the absolute rooted sum of pair coefficients is at least (N−1)/256, even ignoring every positive cover price. No rooted uniform gamma can follow. If supports are required to be connected, the cost of connecting them only worsens the lower bound whenever the connected coefficients have to be represented. One cannot omit them by an overlap test unless an actual identity proves their cancellation.

The example also has a volume-uniform unweighted analytic normalization in a bounded total mark budget. For \(R(z)=\exp(\sum_v z_v I_v)\) and \(\sum |z_v|\le1/4\), pointwise \(|R-1|\le e^{1/4}-1<1/3\), so \(E R\) is zero-free and a bounded analytic log exists. Directional derivatives in \(\ell^1\)-unit directions therefore satisfy ordinary Cauchy factorial control uniformly in N. The mixed second derivatives nevertheless fail rooted spatial summability. This is a finite conditional-law counterexample to deriving an all-depth priced bound from single-vertex probabilities plus factorial analyticity alone, not an approximation to the physics.

The smallest missing kind of input is therefore **uniform summability of connected responses after spatial rooting**, already at order 2, under the same W5 conditional measure after normalization. To close all depths, require a summable connected tree lift or another direct bound of the weighted rooted norm, keeping endpoint/contact and forced incidences and the original coefficient multiplicities.
