# A tree estimate for the odd Wilson parity trial

In [the quantitative ground and thermal parity trial](quantitative_ground_parity_upper.md) an independent estimate for the electric error of the three-color Dirichlet test on a cube of fine side $R$ is
$$
            C(RD/\beta)\exp(CRD/\beta)
$$
after projecting each cube bond to electric dimension at most $D$. Thus choosing $R=\lfloor\beta^{1/8}\rfloor$, $D=\lfloor\beta^{3/4}\rfloor$ gives, in the mass and volume range of that proof,
$$
 |\log(\Lambda_+/\Lambda_-)|\le C(|m|+\beta^{-1/8}),\qquad
 -\log\min(p_+,p_-)\le C[1+N(|m|+\beta^{-1/8})].
$$
The cubic thermal weight outside fine energy differences $|E|<\omega$ is at most $C(|m|+\beta^{-1/8})/\omega$, $1/N\le\omega\le1$.

Choose the same spatial coordinate tree rooted at a corner of the cube. It has depth at most $3R$, with one vertex for each profile site. For each cube bond replace the positive electric convolution's eigenvalue at dimension $d$ by its value at $\min(d,D+20)$. This bounded invertible one-bond operator agrees with the true electric multiplier on the indicated range. After conjugation by its square root every adjoint link matrix (or inverse link matrix) differs from the original by at most $C D/\beta$ in operator norm on the whole spatial Haar space with its three-dimensional auxiliary color space. Indeed each of its three spin shifts changes $d$ by at most two. The ratio of capped square-root multipliers differs from one by at most $CD/\beta$ by the adjacent Bessel bounds; orthogonality of inputs and outputs on each shift gives a uniform norm bound. The frozen tail has ratio one. Write $\epsilon=CD/\beta$.

Work in the whole unprojected Haar–Fock space while manipulating single colored rows. At a subtree with root $v$ let its raw three-component Majorana row be the sum of the profile-weighted local canonical rows of all its descendants, transported along their paths to $v$. A row component has operator norm exactly the profile $\ell^2$ norm on this subtree by its fiberwise Clifford square. Denote the fully conjugated row by replacing each link matrix by the corresponding capped-conjugated link. Canonical Majoranas commute with the gauge convolution. For height at most $H$ let $E_H$ be an upper bound for the ratio of the error in each row component to the profile norm there, for arbitrary subtrees and coefficients. Empty profiles contribute zero; $E_0=0$.

Replace the raw links at one tree depth at a time, from the leaves toward the root. At any stage the ancestors of the changed depth are all raw and its descendants have been conjugated. For any given changed depth the difference in a row component is a sum over edges at that depth. Each term consists of a raw prefix, the change in this one edge's color matrix, and the conjugated row in its child subtree. There is exactly one such term on a path crossing this depth. Work fiberwise in the ancestor spatial links: their raw prefix matrices are ordinary orthogonal matrices. The edge perturbations and descendant rows act only on their respective disjoint spatial bond and descendant Haar variables. Their fermion operators are all odd and their site supports on distinct child subtrees are disjoint. Therefore distinct terms have zero mixed anticommutator, also after taking the adjoint of either term. In particular the norm of their sum is at most the square root of twice the sum of their squared norms; this follows by bounding its squared norm by the norm of its anticommutator with its adjoint.

For child-subtree height at most $h$, an individual term has norm bounded by $C\epsilon(1+E_h)$ times that subtree's profile norm. The fixed three color components cost only a universal constant, and the raw prefix is orthogonal. The sum of the child profile squares at a given depth is at most the original subtree profile square. It follows that the full error at that depth costs at most $C\epsilon(1+E_h)$ times the original profile norm, uniformly in the conditioned ancestor variables. Summing full-depth errors thus permits
$$
          E_H\le C\epsilon\sum_{h=0}^{H-1}(1+E_h)
              \le (1+C\epsilon)^H-1 .
$$
Here the last bound is induction; at a given depth use the maximal remaining child height and a nondecreasing error bound. The anticommutator factor enters only in the coefficient of the one-edge error, and has no independent multiplicative cost per depth.

At the cube root this proves a norm difference at most $e^{C R D/\beta}-1$ in each of the three normalized row components. Their original norms are one. Conjugation respects their ordered product, so its difference is bounded by $C(RD/\beta)e^{CRD/\beta}$. The full product is a gauge-invariant odd operator. To compare with the true conjugation, put the final output projection on $d\le D$ on all pertinent bonds. Each full product monomial traverses a given bond at most three times; hence its vanishing outside inputs $d\le D+6$ there is unchanged by either conjugation. On these inputs and the projected outputs all one-bond electric multipliers of the original monomial conjugation agree with the capped ones, also if the monomial is resolved into intermediate partial paths. All other convolution factors commute through. This proves the asserted estimate on the original physical electric boundary.

The Fock error remains $C(|m|+R^{-1}+R/\sqrt\beta)$. The discarded electric probability costs $CR^3\beta/(D-6)^2$ in the lower norm, by the rectangular ground or cubic thermal estimate. With the displayed $R,D$, each of $R^{-1},R^3\beta/(D-6)^2,RD/\beta$ is $O(\beta^{-1/8})$. The ground variational norm, thermal time-one log convexity, and opposite-parity detailed balance from the cited proof now give the three conclusions.
