# The October moment identity after the compact Wilson–Majorana integral

Use the [actual first-block extraction](../compact_whitening/extraction.md), the ordinary thermal seam, $|m|\le1/2592$ and a fixed coupling on its weak-coupling rectangle. Set the external and retained fermions to zero. Let the coarse links vary near the identity. The Hessian below is that of the logarithm of the **integrated scalar density**; it includes the scalar normalization and the response of the fine Pfaffian through its gauge law. Multiplying the density by a field-independent number leaves this Hessian unchanged.

## Cover limit of the first-block scalar logarithm

Each connected term of the compact proof is an occurrence of a fixed local recipe. The finite stationary iteration and each whitening matrix are polynomials or local functions with prescribed neighborhoods. The fine Pfaffian and inverse are built from fixed local matrix polynomials, connected products and the accretive logarithm homotopy. The remaining Jacobian traces, finite good/rough integrals and overlap clusters each declare their whole actual connected support. Their cutoffs and input probabilities at fixed coupling are independent of the periods. [Compact inverse and logarithm construction](../../stage40_followup_20261124/compact/global_compact_inverse_logarithm.md) · [Compact-map and cluster construction](../compact_whitening/extraction.md)

At identity, translate an occurrence to a specified anchor and follow the same recipe on the infinite covering grid. A connected support with fewer than $n$ cells lifts uniquely relative to its anchor when every coarse period exceeds $4n+4$. Every link or neighborhood examined by that recipe belongs to its declared support. Distinct sites on the lift remain distinct on this torus, its original side-three cell variables and Haar/Gaussian factors are identical, and a closed scalar contraction has trivial thermal sign on the lift. Conversely every such small occurrence through that anchor projects injectively with the same multiplicity. This argument applies before grouping repeated supports. A cluster whose labels repeat one small support still has the same integral and graph weight in both descriptions; absolute convergence sums all such multiplicities. The extensive field-independent normalization can be omitted from derivatives throughout.

Write $b,\rho,\epsilon$ for the positive spatial exponent, common coarse coordinate radius and full rooted log bound in (3) of the extraction. The sum of the absolute second Taylor derivatives of one activity at identity, over all its link coordinates, is at most $2\rho^{-2}$ times its complete coefficient norm. Hence the contribution of supports of size at least $n$ to the anchored Hessian is at most $2\epsilon\rho^{-2}e^{-bn}$, including both possible orders of the derivatives. Comparison through $n$ followed by this tail defines a unique translation-invariant cover Hessian. Equivalently it is the sum of the Hessians of the lifted occurrences. No uniqueness of a four-dimensional continuum limit enters this one-step thermodynamic limit.

## A plaquette kernel for the actual gauge response

Fix one unit Pauli color in the original coarse exponential coordinates; the Hessian is diagonal and equal in the three colors by common conjugation. For one scalar activity on $n$ covering cells, choose a rooted spanning tree of its connected cell graph, adjoining the endpoints of its supported links as in the original declarations. For a real Cartan-valued test link one-form $A$, an Abelian gauge transformation sets its tree values to zero. On a remaining edge $e$, the test then has value equal to the sum of $A$ around the edge and its two tree paths to the root. The loop has length at most $2n+1$. The activity is invariant under these root gauge transformations. Alternatively one can average each local scalar over independent gauges at its vertices first: the full invariant sum is preserved, supports and translated occurrences are preserved, and at identity its derivatives are bounded by the existing uniform norm on gauge-transformed real centers, up to fixed Pauli rotation factors in degree two.

Sort each loop's coordinate steps into axis order, commuting adjacent steps in different axes and cancelling inverse steps of the same axis. Each commutation inserts one oriented elementary plaquette. At most $(2n+1)^2$ commutations suffice. The loop sum is therefore an integral linear combination of plaquette values of $dA$, where $d$ is the original oriented coboundary. Its coefficient absolute sum is at most $(2n+1)^2$ and all used plaquettes are within $3n+3$ lattice steps of the root. Choose the tree and sort order by translated copies on the cover, so they commute with lattice translations. A root can be averaged uniformly over the cells of one occurrence; this counts every occurrence once.

Apply this substitution to both legs of the activity Hessian. The resulting plaquette quadratic form has total coefficient absolute sum at most $2\rho^{-2}(2n+1)^4$ times that activity norm. Its plaquette offsets have length at most $6n+6$. In the translation sum per unit volume, rooting with weight $1/n$ bounds the sum of all pair coefficients by the sum through one root without the divisor. For example the full two-plaquette kernel $P$ has a finite offset sum with the positive weight $e^{b|z|_1/12}$, since
$$
 \sup_{n\ge1}(2n+1)^4e^{(b/12)(6n+6)-bn}<\infty .
$$
This construction uses filling only to bound quadratic **position moments**, so its polynomial area cost is paid from the original exponential bound. The cover Hessian is exactly $d^T P d$. This includes all off-site connected covariance terms from the compact integral.

For clarity, at finite volume one may first differentiate in the original variables, with real coarse tangent directions denoted by $h,l$. The only coarse-dependent part of the integrand in those variables is the outgoing gauge kernel. Write $S(h)$ and $S(h,l)$ for its first and mixed second **log-kernel** variations. The positive lifted scalar expectation at the identity coarse field gives
$$
 D^2\log\rho_{\rm out}[h,l]
 =\mathbb E S(h,l)+\mathbb E[S(h)S(l)]-\mathbb E S(h)\,\mathbb E S(l).
$$
Each first variation is supported at its own outgoing edge. The mixed local second derivative vanishes for different edges. The exponential position bound for the integrated Hessian therefore also bounds the true two-edge covariance after fine gauge and Majorana integration.

## Matching the six-plane response

Write $v_{pq}$ for the cover limits of the 21 curvature coefficients in the extraction, where $p,q$ denote the six unordered plane labels $01,02,03,12,13,23$ and $p\le q$. Their cover limits exist by the same small-occurrence correspondence; the curvature test costs at most $n^2/(4\rho^2)$ times the activity norm. On the constant Cartan-curvature test from (3)–(4) of the extraction source, every $dA$ equals the indicated constant and the local tree gauge reproduces its plaquette sums exactly. Conversely its quadratic Taylor coefficient is precisely the extracted $v_{pq}$, since the constant-source scalar linear derivative vanishes at identity by color invariance. For this Pauli color $\operatorname{tr}(\sigma_i^2/4)=1/2$. Choose the symmetric representative of $P$ by polarization. Its zero-frequency matrix is
$$
 \widehat P_{pp}(0)=v_{pp},\qquad \widehat P_{pq}(0)=v_{pq}/2\quad(p<q).
$$
The factor $1/2$ off the diagonal is needed because the zero-frequency quadratic form sums the two orders. Put $Q(z)=\widehat P(0)\mathbf1_{z=0}$. The exponential summability above and the equality of offset sums are exactly the premises of the [October normalized-curvature theorem](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/WilsonBulk/Vacuum/Quadratic.lean#L23-L51). For every link-type pair and every polynomial $p(z)$ of total degree at most two it gives
$$
 \sum_{z\in\mathbb Z^4\;{\rm offsets}}
   [D^2\log\rho_{\rm out}-d^TQd](z)\,p(z)=0.
$$
On finite tori all winding responses stay in the exact Hessian. The stated three moment cancellations concern its covering limit at the fixed blocking step. It is the curvature response of the integrated Majorana and gauge system at the prescribed coarse field. The perturbative hopping coefficients of the separate unintegrated Pfaffian are calculated in [the earlier response](wilson_majorana_three_moments.md).
