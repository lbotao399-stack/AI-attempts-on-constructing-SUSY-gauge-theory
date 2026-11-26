# Signed fine sources on the funded October calendar

Fix a physical period of the published October $SU(2)$ Wilson family and use its sampled gauge transition at each step, with its actual factor, frame probabilities and noise. Add the [normalized odd-ratio Wilson–Majorana kernel][odd] for the adjoint fermion. Integrate the final gauge field and set its fermion to zero. The fine period in sites will be denoted here by $N$ and the original bare Wilson stiffness by $\beta$. This paragraph distinguishes a period in sites from a mesh *index* in the source. At a fixed physical period the previously kernel-checked bare running law is $\beta/\log N\to11/(3\pi^2)$. The submitted Wilson price is $1-\operatorname{Re}\operatorname{tr}_{\mathbf 2} U_p/2$ in this normalization. In particular $\log N=O(\beta)$ and $\beta=O(\log N)$. [Exact fixed-period coefficient](../../october/selected_lattice_curvature.md) · [Lean theorem](../../october/PhysicalScale.lean)

Constants below are allowed to depend on this fixed period.

For each $0<\epsilon\le1$ there is a constant $c_0>0$ such that if
$$
 m\ge-g,\qquad g=c_0(1+\beta)^{-1-\epsilon},
$$
the absolute clamped probability of a negative oriented Pfaffian is at most $\exp[-c_\epsilon\beta^{2+2\epsilon}\log(2+\beta)]$ for all sufficiently large mesh cutoffs. The bound holds uniformly for *every* nonempty prefix of the fine-to-coarse gauge history. The integral of the full $2q$-row fine-source comass is at most $g^{-q}[1+C\exp(-c_\epsilon\beta^{2+2\epsilon}\log(2+\beta))]$ times its own one signed clamped partition, uniformly in the source order. For prefixes of total spatial ratio $L$ with $L^4\ge C\log(2+\beta)$, the same assertions hold with $g=c_0/(1+\beta)$ and error $C\exp(-c\beta^2)$. These bounds concern the specified fermion extension along the recovered pure-gauge schedule. The mass in the interacting Ward condition is not located by these bounds.

**Terminal matrix at an odd factor.** Write $\ell$ for the last blocking factor in a particular prefix and $L$ for the product of all its factors. Every factor is odd and at least three. At each fixed sampled history the [composed Gaussian transform, equations (5), (8) and (9)][contact] yields
$$
 c_L=\ell^{-1}(I+Q c_{L/\ell}Q^\dagger),\qquad
 H=L^{-1}Q_L^\dagger c_L^{-1}Q_L,\qquad
 \ell^{-1}I\le c_L\le 3I/(2\ell).
$$
Here $c_1=0$, $Q$ is the last centered average and $Q_L$ the ordered product of the averages evaluated in their respective sampled gauge fields. The charge-normalized terminal determinant is $\det(c_L)^{1/2}$ and is retained in full. Site blocks are disjoint, and $\|Q\|\le1$. For a prefix with at least two steps let $\ell_{\rm prev}$ be the penultimate factor. It is at least $\ell$ since [the fitted stages and factors][fits] are nondecreasing toward the ultraviolet. Hence
$$
 \|c_{L/\ell}\|\le 3/(2\ell_{\rm prev})\le3/(2\ell),\qquad
 \ell/L\le 1/\ell .
$$
Deleting the penalty on $r_B/6$ final sites thus costs at most $\binom{r_B}{k}(\ell/L)^k$ for $k$ inserted charge pairs, in either direction. The ratio between the upper and lower bounds on their contact determinants is at most $(1+3/(2\ell))^{r_B}$. These estimates replace the two factors in [(1) of the local deletion proof](october_local_terminal_deletion.md). At the first step the determinant is constant and the pair cost is one.

**Dependence on the published patches.** At level $m+1$ the [input patch radius][patch] is $(J(m+1)+3)\ell_m$. Straight connectors, both endpoint frames and the whole centered fermion cell are therefore contained in an input neighborhood of radius $C(J(m+1)+4)\ell_m$ in each direction. Holding the independent sampling variables fixed as in [the local deletion proof](october_local_terminal_deletion.md), a box of side $b$ in the input lattice can affect a box of side at most $b/\ell_m+C(J(m+1)+4)$ in the output lattice. This includes all changed rows of the cumulative fermion average and all changed contact blocks. For a prefix ending at level $m$, let $J=J(m+1)$. The source's slow-stage bound gives $J(m+1+t)\le J+t$. The products of subsequent blocking factors are at least $3^t$. Iteration from a rectangle of side at most $2B$, with $B=\lfloor(1+\beta)^{(1+\epsilon)/2}\rfloor$, gives a final side at most
$$
 2B/L+C\sum_{\substack{t\ge0\\\mathrm{earlier\ steps}}}(J+t+4)3^{-t}
 \le 2B/L+C'(J+4).
$$
Thus $r_B\le C[(B/L)^4+(J+4)^4]$. The [fitted logarithmic cost][fits] gives $J^2\log2\le\log\ell$: the logarithm in its numerator is at least $\log2$ since the real column parameter is at least one and the remaining costs are nonnegative. At the very first step only $Q_1$ from fermion averaging the original fine field enters $H$, and $c_L=I/\ell$. The sampled outgoing gauge links do not occur in these two matrices. Their integration is one; here $r_B\le C(1+B/L)^4$ irrespective of the patch.

**Exceptional rectangles.** Choose $h^2=\eta^2(1+\beta)^{-1-\epsilon}$ in the [two-plaquette conditional test](../ward_ensemble/bare_wilson_plaquette_gap.md). With $\eta$ fixed sufficiently small, each private pair fails with probability at most $(1+\beta)^{-\epsilon}/64$ after the affected terminal penalties are deleted. The same test works for every complementary polynomial and fixed exterior. For $M\ge B^4/81$ disjoint pairs the probability that at least half fail is bounded by $4^{-M}(1+\beta)^{-\epsilon M/2}$. On the complementary rectangles the gradient bound $\|x\|^2\le(2592h^{-2}+650B^2)W$ holds. Choose $c_0=[2(2592\eta^{-2}+650)]^{-1}$. On the intersection of the good rectangle events $\operatorname{Re}D_W(m)\ge gI$.

Apply forward deletion and reverse insertion of the affected pairs and the maximum over $g^q I_q$ exactly as in the [all-order estimate](october_local_terminal_deletion.md). For a prefix of at least two steps the logarithm of its error parameter is bounded by
$$
 4\log N-\frac{B^4}{81}\left[\log4+\frac\epsilon2\log(1+\beta)\right]
 + C[(B/L)^4+(J+4)^4]
 \left[\log(1+3/(2\ell))+2\log(1+1/(\ell g))\right].       \tag{1}
$$
The contribution of $(J+4)^4$ is at most $C\log^3(2+\beta)$ uniformly in $\ell$. Indeed for $\ell\le(2+\beta)^4$, the logarithmic cost bounds $(J+4)^4$ by $C\log^2(2+\beta)$, and $g^{-1}\le C(1+\beta)^2$. For $\ell>(2+\beta)^4$ use $C(1+\log^2\ell)(1+\beta)^2/\ell$, bounded uniformly. The other positive cost is at most $C(B/L)^4\log(2+\beta)$. At the first step the analogous cost is bounded by $C[1+(B/L)^4]\log(2+\beta)$ using the direct centered fermion cell.

For each fixed $\epsilon>0$, it suffices that $L^4\ge C_\epsilon$ to absorb this last cost into half the negative logarithmic term in (1). As the mesh cutoff tends to infinity, its very first factor tends to infinity by the source's deep-stage condition and logarithmic cost. All nonempty prefixes therefore satisfy this requirement simultaneously. The negative term dominates both $4\log N$ and $C\log^3(2+\beta)$, giving an error parameter at most $\exp[-c_\epsilon\beta^{2+2\epsilon}\log(2+\beta)]$. With $\epsilon=0$ use the remaining $-(\log4)B^4/81$ term and $L^4\ge C\log(2+\beta)$ instead. The signed vacuum and source conclusions follow from $M\le I_0/(1-\lambda)$ in the local deletion proof.

There is also a single window approaching the inverse-coupling scale from below. Write $a$ for the first fine-to-coarse factor and take $\epsilon=A/a^4$ with $A$ fixed sufficiently large. Eventually $0<\epsilon\le1$. In (1), since $L\ge a$, the negative term $-B^4\epsilon\log(1+\beta)/162$ absorbs the positive $C(B/L)^4\log(2+\beta)$ uniformly. The term $-(\log4)B^4/81$ still dominates the remaining positive costs. Thus every nonempty prefix admits $g=c_0(1+\beta)^{-1-A/a^4}$ with signed error at most $C e^{-c\beta^2}$. At the first blocking step the direct [degree-48 conditional argument](first_funded_odd_ratio_sign.md) gives the full inverse-coupling window for every allowed odd factor.

[odd]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md
[contact]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md
[fits]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean#L86-L118
[patch]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L48-L54

[Independent AI scope review](october_terminal_deletion_review.md)

Lean 4.32.0 checked the fitted-stage inequality and divergence of the actual factors, and the finite binomial estimate with absorption and a signed denominator. Each module produced identical objects against the independent and release builds. The geometric deletion and the physical clamped-source estimates are the analytic arguments above. [Calendar module](../../october/OctoberFittedBlockCost.lean) · [Calendar replay](../../october/fitted_block_cost_replay.json) · [Source-order module](../../october/OctoberClampedSourceBudget.lean) · [Source-order replay](../../october/clamped_source_budget_replay.json)
