# Nonuniform rooted branching criterion for original W5 labels

This is an alternative sufficient bound derived from the [pinned W5 signed tree estimate and cover subadditivity, Eqs. (25)–(26)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8014eea95b68db9e201be6f1b2e8929e86e68a15/n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md#L340-L367). It does not assert that the original scalar Eq. (17) holds, that replacing that rubric is authorized, or that actual W5 activities have been constructed. All inherited hypotheses remain in force: even activities in the same marked domain, nonnegative cover price, and the original reflexive symmetric conflict relation with intersecting supports on conflicting labels. Preserve repeated occurrences, exact support, normalization and physical sources. An anchor reserve is additional slack, not a change of chart.

## Rooted condition with label-dependent budgets

Let \(C_i=\mathrm{coverNumber}(B,X_i)\), and let \(b_i\) be a valid complete absolute majorant (on the actual marked neighbourhood, optionally by summing Taylor prices at fixed auxiliary radii, with no change to physical \(h,\rho\)). In the jet case choose an available anchor-recentering reserve \(\epsilon>0\); otherwise use \(\epsilon=0\). Put \(\lambda_i=b_i e^{(a+\epsilon)C_i}\). Suppose \(r>1\), and there are finite nonnegative \(A_i\) such that
\[
 r\sum_{j:R(i,j)}\lambda_j e^{A_j}\le A_i,\qquad
 H=\sup_x\sum_{i:x\in X_i}\lambda_i e^{A_i}<\infty.
\]
The row sum includes the diagonal \(j=i\): repeated label occurrences cannot be removed from the tree estimate. Overlap is an optional superset for bounding a row but must **not** be promoted to actual conflict in the gas identity.

To prove sufficiency, scale each weight by \(r\), fix a label \(i\) on a tree root, and bound the rooted exponential generating series by nonnegative labeled trees. At finite depth, the corresponding tree weights satisfy
\[
 T_i^{(0)}=r\lambda_i,\qquad
 T_i^{(d+1)}=r\lambda_i\exp\!\left(\sum_{j:R(i,j)}T_j^{(d)}\right).
\]
The exponential counts a root's unordered children with the correct child factorial, giving the usual rooted-labeled tree weight \(1/(n-1)!\) with their occurrences distinct. Induction shows \(T_i^{(d)}\le r\lambda_i e^{A_i}\); finite truncation then monotone exhaustion gives the same bound at infinite depth. The pinned signed bound (25) majorizes each absolute Ursell coefficient by those trees; (26) permits the prescribed union-cover price to be charged to the labeled factors. For a cluster hitting \(x\), sum over root occurrences whose support contains \(x\). The union of possible roots costs at most the factor \(n\) between \(1/n!\) and \(1/(n-1)!\). Thus the tail over terms with \(n\ge m+1\) occurrences is at most \(r^{-m}H\) after removing the weight dilation. For anchored jets with separate recentering reserve, multiply by the exact W5 factor \((2B+1)^{4\,\mathrm{power}\,\mathrm{order}}(\mathrm{power}\,\mathrm{order})!/\epsilon^{\mathrm{power}\,\mathrm{order}}\) from Eq. (12). There is no derivative claim for masked activities without the actual restoration argument.

## Type or stratum version

Partition original labels by one fixed type per label, without changing the supports or splitting Taylor coefficients into new labels. Candidate type names can be:

- \(R\): regular base activity;
- \(M\): marked regular activity, if it really has an independent original ID;
- \(D_k\): named defect activity whose fixed recorded support carries a stratum or certificate of \(k\) local defect witnesses;
- \(F_k\): an activity in the existing signed forced-restoration representation, if supplied.

The distinction is definitional only until checked against the original ledger. If a label includes several sectors, use its true total \(b_i\), or a fixed record-level tag and all terms on the same price. A type index does not justify differentiating an eligibility event or replacing source-stability of the normalized law.

Find numerical upper bounds
\[
 K_{st}\ \ge\ \sup_{i:s(i)=s}\sum_{j:s(j)=t,\ R(i,j)} \lambda_j,\qquad
 L_t\ \ge\ \sup_x\sum_{i:s(i)=t,\ x\in X_i}\lambda_i.
\]
For finite or summably many types it suffices to find positive \(A_s\) with \(r\sum_t K_{st}e^{A_t}\le A_s\) for every \(s\), and \(\sum_t L_t e^{A_t}<\infty\). A joint site maximum may be sharper than a sum of separate suprema. For example, if defects \(D_k\) have bound \(u_k\) per label, conflict multiplicities \(n_{s,k}\), and rooted multiplicities \(h_k\), their required numerical rows are \(K_{s,D_k}\le n_{s,k}u_k\) and \(L_{D_k}\le h_k u_k\) when those multiplicities are valid. If the complete normalized coefficient admits a factored implementation \(u_k\le c_k p^{\lceil k/\chi\rceil}\), insert that bound; the probabilistic event input by itself does not give that complete coefficient price or any differentiability of flags. All defect, reverse regular, and restoration rows have to be controlled, not merely the large-defect self row.

**Minimum physical inputs for one real check:** a frozen normalizer, support-complete original label ledger and conflict rows with diagonals; valid scalar or full ordered-jet \(b_i\) (including physical source and contact factors, coefficient errors and marked domain), per-type rooted hit and neighbor-row price arrays, and a signed restoration identity/price for any forced sector. To extrapolate across volume, prove these row and hit arrays uniformly or replace them with certified formulas. Check a positive vector and an explicit \(r>1\), and report the largest row use and absolute \(H\). If such a table is not available, the route remains untested regardless of geometric counts or favorable model events.

## Independent exact finite control

At \(a=0\), let the central defect label have \(X\) all 10 sites and weight 0.01, with nine mutually disjoint regular singleton leaves of weight 0.12 and one restoration singleton leaf of weight 0.02. Declare the original conflict reflexive and exactly the star on distinct labels. With \(r=1.1\) and budgets \((A_D,A_R,A_F)=(2,0.4,0.2)\), the exact rational exponential-upper certificate proves left sides respectively below \(1.880439,0.278201,0.108151\), all within budgets. The actual joint site bound is \(H<0.26\). At \(B=0\), a regular singleton alone has \(b=0.12>1/(4e)\), so the scalar W5 requirement cannot hold at any reserve \(\delta\) in this control; even the common-\(A\) branching inequality fails because the defect neighbor row exceeds \(1/e\). This is a mathematical example of gain from nonuniform pricing, not an instance of the tagged gauge law.

Reproduce with `python3 hit_weighted_branching.py`. Bounds use rational Taylor sums and conservative rational remainder, not a floating feasibility claim.
