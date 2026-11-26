# A signed two-block estimate conditional on the fine curvature

Use the positive law with the original two October gauge kernels and the absolute joint Majorana Pfaffian. Condition on the event that all fine enclosing patches satisfy the plaquette-chord test of the [good-cell comparison](absolute_joint_mean.md). Let $V_2$ denote the number of nine-cells and $z_1$ the first outgoing noise stiffness. With the final links integrated, the negative-sign probability tends to zero uniformly over the fine fields on this event if
$$
\limsup_{z_1\to\infty}\frac{\log V_2}{z_1}<\frac9{2097152}.
$$
After averaging the fine fields and summing the tags on the same event, the normalized signed mean of $\operatorname{Re}L_2$ then exceeds $I/72$ throughout $-1/2592\le m\le0$ for sufficiently large $z_1$.

**One outgoing link.** First fix the fine links and the complete genuine first-step tags. Each outgoing link then has its own fixed prediction. Hold the other outgoing links fixed. The density in the remaining link is proportional to $e^{-z_1\,{\rm price}}|P|$ against probability Haar, where $P$ is the joint Pfaffian. The [auxiliary charge-matrix elimination](joint_pfaffian_boxes.md#degree-of-the-full-joint-pfaffian-in-one-link) gives quaternion degree at most 24 in this link. The original chord squared is twice the price. On an angular cap of radius $0<r\le\pi/2$ about the prediction the price is at most $r^2/2$. The [Haar interpolation constant](joint_pfaffian_boxes.md#an-explicit-haar-fraction) satisfies $\int_{\rm cap}|P|\ge c_{24}(r)\int|P|$ at every exterior. Thus at any positive conditional normalization the probability of a chord error larger than the tolerance $\eta'$ is at most
$$
q=\min\!\left(1,\frac{\exp[-z_1((\eta')^2-r^2)/2]}{c_{24}(r)}\right).
$$
For $r=z_1^{-1/2}$ the interpolation formula and $\sin(r/2)\ge r/\pi$ give $q\le C z_1^{51/2}e^{-z_1(\eta')^2/2}$ for $z_1\ge1$, with a fixed finite $C$. Conditional integration applies the same bound successively on any prescribed set of distinct links. The product cost holds for the correlated absolute-Pfaffian measure.

**Nine cells.** Keep the original fine-patch tolerance and choose $\eta'=1/1024$ for this sign estimate. With $\kappa=173/2052000$, the good joint form on a cell has lower coefficient $c'=643/21600-\kappa/4-16\eta'$. In the [face-neighbor proof](deep_bad_cells.md), strict positivity of the good and fringe region uses only
$$
c'-\frac{33}{2592}=\frac{11417}{8208000}>0 .
$$
Consequently a negative joint sign requires a deep cell for this tolerance. If all fine patches pass, each of that cell and its eight distinct neighbors must have one of its 216 internal intermediate bonds outside tolerance. Those nine bond sets are disjoint. Taking the union over the possible bonds and cells gives the conditional estimate
$$
\mathbb P(\operatorname{Pf}<0\mid U,\text{first tags})
\le \min\!\bigl(1,V_2\min(1,216q)^9\bigr)
$$
for every fine-good $U$ and tag of positive likelihood. The conditional normalization there is positive: an open neighborhood of all predicted intermediate links consists of good cells and has positive joint Pfaffian. Without conditioning on global fine goodness, the fixed-cell bound on the probability of being deep gains the probability that a fine test fails anywhere in the nine enclosing patches.

The exponent $9(\eta')^2/2=9/2097152$ proves the stated limit. After integrating the original fine law restricted by its gauge-invariant plaquette event, residual gauge rotations preserve the measure conditioned on either sign. The [signed orbit estimate](gauge_orbit_mean.md) gives the lower bound $[(1-p_-)139/864-4p_-]/(1-2p_-)$ for the normalized signed Hermitian mean, where $p_-$ is the negative-sign probability after integration. It exceeds $1/72$ once $p_-<127/3571$.

**Fixed final links.** Restore the second tag-summed kernel at stiffness $z_2$, evaluated at any fixed final field. Let $b_2$ bound the number of affected second-step bond factors under a change to one intermediate link, including the factors incident to sites whose frames or tag probabilities can change. The source's [finite-patch deletion estimate](joint_pfaffian_boxes.md#removing-the-affected-tag-factors) bounds the supremum-to-infimum ratio of this kernel by $e^{2b_2z_2}$ with all other links fixed. The one-link estimate gains this factor; the nine-link estimate gains at most $e^{18b_2z_2}$. The same signed conclusion holds uniformly in the fixed final field provided
$$
\limsup_{z_1\to\infty}
\left(\frac{\log V_2}{z_1}+18b_2\frac{z_2}{z_1}\right)
<\frac9{2097152}.
$$
The residual rotations now fix the embedded final sites. Both signed estimates retain the fine-curvature restriction. Its removal on the interacting mass trajectory requires control of deep clusters containing failed fine tests.

[Independent AI scope review](noise_cluster_review.md)
