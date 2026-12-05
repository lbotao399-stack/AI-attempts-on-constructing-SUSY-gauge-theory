# Holomorphic lifted scalar with a uniformly accurate sparse evaluation

Issue #305, adjoint overlap C14/C15. Li Botao, operator. OpenAI Codex, derivation. Input `aef0a88ea57a9a90a107a5285b9737bac503d039`. Use the physical intermediate width $b$, nested cells, original $Q_b$, plaquette chord $d_f$, and $\eta=2^{-12}$ from the [smooth-row proof](smooth_adaptive_physical_rows.md). Write $V=N^4$. There is a positive lifted scalar with a nonvanishing holomorphic extension to the simultaneous oriented-link polydisc of radius
$$
 \rho=\frac{c}{b^2\lceil4\log_2 N\rceil} .                              \tag{1}
$$
Here $c>0$ is an absolute constant for the fixed collar. Its fine inverse obeys an exponential locality estimate on the whole disc. On real fields, evaluating the original source and vacuum using only the active rows of the [smaller-space comparison](adaptive_original_terminal_ratio.md) and this analytic scalar costs at most $C N^{-8}$ in the logarithm of the common scalar multiplier. The comparison is multiplicative at each field, including on either zero set.

## Real comparison and the correction in original vacuum units

Put $k=\lceil4\log_2 N\rceil$. For every parent $C$ of side $l=3a$ use
$$
 u_f=l^4d_f^2/\eta^2,\qquad
 \mu_C=2\left[1-\prod_{f\ {\rm inspected\ faces\ of}\ C}(1+u_f^k)^{-1}\right].
$$
Let $J$ be the sum of $\mu_C^2 P_A/(7a^2)$ on its proper children at every side, where $P_A=Q_A^*Q_A$ on the real slice. Set $A=D+t_bQ_b^*Q_b+J$. At real links $0\le\mu_C\le2$. If any $u_f\ge1$ then $\mu_C\ge1$, so the [sharp lift](adaptive_physical_block_lift.md) gives $\operatorname{Re}A\ge1/(28b^2)$. Define $A_{\rm act}$ by keeping exactly the same weights on parents with $\max_f u_f>1/4$ and omitting the other parents. All sharp proper leaf pins remain dominated. The same lower bound holds for $A_{\rm act}$. The face-witness and original-measure rank estimates hold for its rows, with $\eta/2$ in the counting threshold.

On an omitted parent, $\mu_C\le2\sum_f u_f^k\le C l^4 4^{-k}$. Each side $l$ has at most $V/l^4$ parents, with at most 81 children of rank twelve and coefficient $1/(7a^2)$. Therefore
$$
 A-A_{\rm act}\ge0,\qquad
 \operatorname{Tr}(A-A_{\rm act})\le C V b^2 16^{-k}.
$$
Along the straight addition of this positive Gram operator, all inverses have norm at most $28b^2$ and nonnegative Hermitian part. Both Pfaffians are positive in the original orientation. Their real log ratio $\xi=\log[\operatorname{Pf}(CA)/\operatorname{Pf}(CA_{\rm act})]$ thus obeys
$$
 0\le\xi\le14 b^2\operatorname{Tr}(A-A_{\rm act})
       \le C V b^4 16^{-k}\le C N^{-8}.                                \tag{2}
$$
The Pfaffian derivative gives the factor $1/2$ here. In the [exact original terminal formula](adaptive_original_terminal_ratio.md), use the active Schur matrix and the scalar $e^{-\xi}\operatorname{Pf}(CA)$. All Haar weights, Berezin signs, index sectors and contacts are retained. Replacing that scalar by $\operatorname{Pf}(CA)$ multiplies both undivided densities by the same number in $[1,e^{CN^{-8}}]$. Consequently the ratio of integrated top and vacuum densities changes by at most that factor in either direction, and the discarded large-row sets retain their exponential bounds in physical vacuum units. The piecewise row deletion is used for the real evaluation only. The matrix used in (1) keeps all rows.

## Simultaneous complex link perturbations

In the [original complex chart](marked_locality.md), vary every link by left multiplication by the exponential of its three complex Lie coordinates, each of magnitude at most $r$. Use inverse transports on every reversed path, including in the analytic continuation of the adjoint means. Use $\mu_C^2$, with no conjugation. On its real center let $u_f^0$ be the value of $u_f$. For a face transport $R=\operatorname{Ad}U_f$, its chord square extends as $\operatorname{Tr}[(1-R)^T(1-R)]/2$, since $R$ is complex orthogonal. The change of $R$ is $O(r)$ on a fixed small radius, uniformly in the center, because it contains four oriented links. At the real center $\|1-R\|=d_f$. Expanding the bilinear trace gives
$$
 |u_f-u_f^0|\le C[l^2r\sqrt{u_f^0}+(l^2r)^2].
$$
First allow radius $r_l=c_0/(k l^2)$ local to this parent. Choose $c_0$ sufficiently small. If $u_f^0>1/8$, the relative change is bounded by $C c_0/k$, so $|(u_f/u_f^0)^k-1|\le1/2$. In particular $|1+u_f^k|\ge1+(u_f^0)^k/2$. If $u_f^0\le1/8$, then $|u_f|\le1/4$ and every reciprocal factor has modulus at most $\exp(C4^{-k})$. There are at most $Cl^4$ inspected faces. Their small-factor cost is bounded by $\exp(C l^4 4^{-k})\le C$ since $l\le N$. This proves holomorphy and a uniform bound on $\mu_C$ throughout $r_l$. It gives the sharper bounds
$$
 |\mu_C|\le C l^4 4^{-k}\quad\text{if }\max_f u_f^0\le1/8,
 \qquad |\mu_C-2|\le C8^{-k}\quad\text{if }\max_f u_f^0\ge8 .
$$
For the first use the product telescoping identity about one; for the second keep the single largest denominator. Apply the one-variable Cauchy estimate along the simultaneous perturbation ray about the real field to $\mu_C^2$, or to $\mu_C^2-4$ on the saturated cells. At radius $r\le r_l/4$, its change is bounded by $C k l^2 r$ times $l^44^{-k}$, $1$, or $8^{-k}$ in the small, intermediate or saturated ranges respectively.

For a fixed input or output site all parents containing it make one nested chain. Their inspected face sets are nested. Passing to the next larger side multiplies their real maximum $\max_f u_f^0$ by at least $3^4$. Thus at most one side has maximum strictly between $1/8$ and $8$. The sum of the three Cauchy amplitudes along the chain is at most $C$: the small-side sum is at most $C b^4 4^{-k}$ and the large-side sum is at most $C(1+\log b)8^{-k}$.

In each child the analytically continued $P_A$ uses one path product of length at most $8a$ in each site entry, with coefficient $a^{-4}$. Hence its row and column sums of block norms are bounded by a constant and its change by $Ca r$ in these norms when $r\le r_l/4$. These bounds survive conjugation by $W=e^{\alpha f}$, $\alpha=2^{-22}/b^2$, for any real graph-Lipschitz $f$ of constant one, as each entry spans at most $4a$ sites in graph distance. Taking the row and column sums along each site chain, the perturbation of $WJW^{-1}$ from changes of $\mu_C^2$ costs at most $Ckr$ because $l^2/a^2=9$. Changes of transported projections cost at most $Cr\sum_a a^{-1}\le Cr$. The same reasoning bounds the perturbation of the top projection times $t_b$ by $Cr$. The weighted Wilson contour for $D$ gives the same $Cr$ bound for its complex perturbation: each complex weighted hop is within $Cr$ of the weighted real hop, where the resolvent is uniformly bounded, and the resolvent identity applies on the fixed contour. Thus
$$
 \|W[A(\mathrm{perturbed})-A(\mathrm{real})]W^{-1}\|\le C k r.
$$
For the real center the conjugation error from $D$, $t_bQ_b^*Q_b$, $J$ is at most $(2800+24+48/7)\alpha<1/(56b^2)$, using $\mu_C^2\le4$ in the [weighted real proof](smooth_adaptive_physical_rows.md). Choose $c$ in (1) so the previous complex perturbation costs at most $1/(112b^2)$ and $\rho\le r_l/4$ on all sides. The Neumann series then gives
$$
 \|W A(\mathrm{perturbed})^{-1}W^{-1}\|\le112 b^2 .                     \tag{3}
$$
Choosing $f$ as the distance to the input support yields decay $\exp[-2^{-22}d/b^2]$ for output at distance $d$. The Pfaffian is holomorphic with no zeros on the common polydisc and admits the log branch fixed by its positive real value at the center.

## Analytic marked bounds for the scalar

On a fixed smaller common polydisc a single marked link derivative of $A$ has trace norm at most $Ck$, uniformly in $N$ and in the center of the original real chart. For the rational weights use Cauchy again in one marked direction at the local radius $r_l$: inside a sufficiently small fixed fraction of that disc the bound for the derivative of $\mu_C^2$ is $C k l^2$ times the same three amplitudes. One may use the larger disc about the original real center for this Cauchy estimate. A left exponential perturbation of one already perturbed link of size at most $c_1r_l$ lies in that chart after decreasing $c_1$, by the uniformly analytic matrix exponential and its inverse logarithm near identity. The mark touches only six faces. Every parent whose weight it differentiates belongs to the chain of some site within four steps of a vertex of one of those faces. There are boundedly many such site chains. Multiplication by $1/(7a^2)$ and the chain sum above bound the trace norm by $Ck$, since each parent has at most 81 children of rank twelve and their complex projections have bounded trace norm. Derivatives on the transport rows themselves cost $C\sum_a a^{-2}$: at any scale at most boundedly many children contain the mark and the differentiated product still factors through root coordinates. The uniformly bounded contour with a fixed-rank Wilson hop covers the marked $D$. This proves the trace-norm assertion.

For ordered invariant link derivatives, allowing repeated sites or generators of norm at most one, (3) and the log-Pfaffian derivative now give
$$
 |\nabla_{e_1}\cdots\nabla_{e_j}\log\operatorname{Pf}(CA)|
 \le j!\,(Ck b^2)^j,\qquad j\ge1.                                      \tag{4}
$$
Indeed the first derivative is bounded by $C k b^2$ on the smaller disc. Apply Cauchy to the remaining $j-1$ ordered exponential parameters at radii $c/(jk b^2)$. Even when all act on one link the product stays in the smaller chart by the matrix product and logarithm bounds. Extracting the mixed first coefficients realizes the invariant derivatives in their specified order; $j^{j-1}\le e^j j!$ absorbs the radius loss. This estimate concerns the lifted scalar. Holomorphy of the original residual gauge integral in its physical normalization remains open.
