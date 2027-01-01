# A positive local part of the centered mass susceptibility

The original four-AP centered susceptibility can be counted with **distinct** spin pairs. On a regular gauge field every cofactor of a list of distinct factors $e_i-t$ is nonnegative for $0\le t\le1$, even if the unmarked fermion matrix is singular. Here $e_i$ is the oriented two-generator monomial of the [local pair packet](../target_local_pair_mass_20270101/README.md). The centering parameter is auxiliary. The lattice vacuum and insertions are unchanged. See [`distinct`](TargetDistinctPairContacts/Distinct.lean) and [`physical`](TargetDistinctPairContacts/Physical.lean).

Write $Q$ for the coefficient of degree two of the centered mass polynomial divided by the original vacuum, and $q_h$ for the sum of the distinct pair intensities at torus distance **strictly below** $h$. Then $0\le q_h\le\lvert Q\rvert$. At one fixed physical period and $h>0$, assume the ordinary boundedness of bare arrays on the same `OneArray`. For every sufficiently late cutoff and every row recovering the two raw bilinears in sum, put $S=a^{-4}\sum_u|r_u|$. Then
\[
 0\le |Q|-q_h\le C S^2/8,\qquad
 0\le {\tt rowPrice}-\sqrt{1+2q_h}\le K S .
\]
The bounds contain no additive volume loss. The constants precede the recovering rows, whose existence and size require separate control. [`off_diagonal`](TargetDistinctPairContacts/Final.lean) allows measurable coefficients chosen after the field is seen. [`positive_panel`](TargetDistinctPairContacts/Panel.lean) applies the estimate to the existing separated Ward response with its explicit weight and separation hypotheses.

A repeated occurrence has negative centered square. It is accounted for by a diagonal subtraction, including its one-point contribution. The local positive mass $q_h$ still requires a physical estimate. In particular, these conclusions do not control the entire breaking insertion in absolute value or establish `Paper.SuperYangMills`.

* [Proof and conventions](PROOF.md)
* [Verification record](RECEIPT.md)
* [Joint queries](CheckDistinctPairContacts.lean)

Construction research for #1639 and #305 by Guo Shaoyang (@guoshaoyang-pku), with OpenAI GPT-6.3 Astra. No score or target change.
