# Curvature error of the first Wilson–Majorana fluctuation propagator

On the side-three Wilson block, parallel transport of the zero-field inverse approximates the actual lifted gluino propagator. The error vanishes on every adjoint-flat field, including nontrivial winding sectors. For the original positive-mass thermal Wilson gauge marginal we obtain a volume-independent $O(g)$ bound on the exponentially weighted row and column sums of blockwise root-mean-square errors.

Wilson–Majorana route, W5 follow-up to [Issue 119](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/119), within the open C15 criterion. Main input 8a3955f7e378c1e7779e4e9123f4a83a8ce63e84. The [conditional-measure handoff](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/133) records the missing connected estimate. We use the merged [physical block, (1)–(11)](../../../stage30_20261124/wilson/fine/gap_and_locality.md), [source formula, (1)](../../../stage30_20261124/wilson/fine/source_module.md) and [one-plaquette pressure bound, (17)–(18)](../../../stage41_physical_20261125/sources/complete_canonical_curvature_bound.md). Author: OpenAI Codex, requested by the project collaborator. [Finite checks](verify.py) · [separate AI scope review](review.md).

## Kernel and norm

Use periodic compact $SU(2)$ links on a four-torus with periods divisible by three, spatially periodic and temporally antiperiodic spinors, and $|m|\le\delta=1/2592$. Put $L_U=D_W(U,m)+Q_U^\dagger Q_U$ and $G_U=L_U^{-1}$. Each $Q_U$ row contains all 81 sites with coefficient $1/9$ and the original forest transports. Lift the unit-link operator to $\mathbb Z^4$ with the same cell origins. Write its inverse kernel as $g_0(x,y)\otimes I_3$ in spin and color. It is periodic under simultaneous cell translations and can depend on both positions separately.

Lift the links periodically to the cover. Let $P^\uparrow_U(x,y)$ be adjoint transport back to $x$ along the path from $x$ to $y$ in increasing coordinate order, with monotone signed steps. Define $P^\downarrow$ by decreasing order. Dress $g_0(x,y)$ with the average of these two transports and then sum over all lifts $y+Nk$ with factor $(-1)^{k_0}$, where $Nk$ denotes the vector of period multiples and coordinate zero is time. Call this torus kernel $T_U$. The prescription retains windings and endpoint gauge covariance. Reversing a path exchanges the two orders, preserving the transpose relation of the Majorana kernel.

Let $d$ be fine graph distance, embedding coarse sites at their fine roots. For a kernel $K$ and probability law $\nu$, let $k_{xy}=(\mathbb E_\nu\|K(x,y)\|_{\rm op}^2)^{1/2}$. Define $\|K\|_{s,2;\nu}$ as the larger of the maximum row sum and maximum column sum of $e^{sd(x,y)}k_{xy}$. A point mass gives the ordinary weighted block Schur norm. Put $b_p=\|I-\operatorname{Ad}U_p\|_{\rm op}$, $u_2=\sup_p(\mathbb E_\nu b_p^2)^{1/2}$, and
$$
\theta=\tfrac18\log(1+\delta/18),\qquad B=2/\delta,\qquad 0\le s<\theta,\qquad t=\theta-s.
$$
Define the volume-independent constant
$$
 C_s=\tfrac92 B^2 e^{8s}
 \left(\sum_{r\in\mathbb Z^4} e^{-t|r|_1}\right)
 \left(\sum_{r\in\mathbb Z^4}(16+|r|_1)^2 e^{-t|r|_1}\right).
$$
For any probability law on the links, including a deterministic background,
$$
\boxed{\ \|G_U-T_U\|_{s,2;\nu}\le C_s u_2.\ } \tag{1}
$$

## Proof

1. **Inverse estimate.** The physical cell variance inequality gives $\operatorname{Re}L_U\ge\delta I$ also on the cover by summing over cells on finitely supported vectors. The same estimate for the adjoint gives surjectivity and inverse norm at most $1/\delta$. The eight hops have norm at most one each. The pin has row and column sums at most $81/81=1$. Pin endpoints are at distance at most eight, although the path via the root can have sixteen edges. Conjugating by $e^{\theta f}$ for bounded real 1-Lipschitz $f$ changes the operator by at most $9(e^{8\theta}-1)=\delta/2$ by the Schur test. A Neumann bound and a truncated distance function give a deterministic inverse-block majorant $B e^{-\theta d(x,y)}$ on both torus and cover. In particular the periodization above converges absolutely.

2. **Residual on the cover.** Compute $R=L_U T_U-I$ first with cover kernels. For either order $o$, each term of $L_U(x,z)$ is a spin coefficient $l_w$ times transport along its actual path $w:x\to z$. The diagonal mass and Wilson identity have an empty path and zero discrepancy. The other terms have length at most sixteen and endpoint displacement at most eight. Sums of $\|l_w\|$ by row or by column are at most nine for these other terms, counting every pin pair. In $L_UT_U$, subtract the direct transport $P^o_U(x,y)$ times the free product. Summing the latter over $z,w$ gives the identity since $L_0G_0=I$. Each residual term thus contains $l_w g_0(z,y)$ times the difference between two transports, on the concatenation of $w$ with the ordered path $z\to y$ and on the ordered path $x\to y$.

3. **Plaquette count.** Stably sort the concatenation by axis in order $o$, then cancel inverse pairs within each axis. This gives the direct path. Each interchange of adjacent distinct axes costs $b_p$ for the intervening square, since transport outside that square is unitary and its orientation can only invert or conjugate the holonomy. Cancellations cost zero. Writing $n=|z-y|_1$, at most $(16+n)^2/2$ swaps suffice. Their plaquettes and multiplicities are determined by the paths. Minkowski's inequality bounds the root-mean-square transport difference by $(16+n)^2u_2/2$ for either order. This uses no independence.

4. **Sum and periodize.** Charge $e^{sd(x,y)}\le e^{8s}e^{sn}$. In a row sum, sum first over paths $w$ from $x$, then over $y-z$. In a column sum, sum over $z-y$, then over incoming $w$ at $z$. Either sum for $R$ is at most $(9/2)Be^{8s}u_2\sum_r(16+|r|_1)^2 e^{-t|r|_1}$. Boundary-sign periodization preserves this upper bound by the triangle inequality and simultaneous period translations of the cover kernel. Periodization commutes with the finite-range $L_U$, giving the actual torus residual. On the torus $T_U-G_U=G_U R$. The left factor has a deterministic block envelope with weighted row and column sums at most $B\sum_r e^{-t|r|_1}$ by choosing one minimal lift per displacement. Apply Minkowski entrywise and multiply the deterministic Schur envelopes to get (1). No product estimate for two arbitrary random kernels is used.

## Quadratic source kernels and a positive gauge law

Use the same actual $Q_U$ and $C$ on both sides of the comparison. Substituting $T_U$ for $G_U$ in the three source kernels gives the following multipliers of $C_s u_2$ in the norm of (1).

| Kernel | Multiplier |
|---|---:|
| $G_U C^{-1}$ (fine source contact) | $1$ |
| $\sqrt3 G_U Q_U^\dagger$ (mixed source and coarse field) | $9\sqrt3 e^{8s}$ |
| $3I-3Q_U G_U Q_U^\dagger$ (coarse Dirac operator) | $3e^{16s}$ |

The charge matrix is unitary. Before charging root distance, the deterministic row and column sums for $Q_U$ are $9$ and $1/9$, reversed for $Q_U^\dagger$. Each factor pays at most $e^{8s}$. Multiplying the row bounds separately from the column bounds gives the last multiplier. This controls the three quadratic kernels with all twelve fine spin/color entries. The scalar Pfaffian and the Berezin normalization remain as in the exact source formula.

For an application under a specified physical gauge law, take the original positive-mass thermal Wilson–Majorana marginal on the unfluxed cubic torus, $0<m\le1/2592$, $N\in3\mathbb N$, $0<g\le1$, $\beta=4/g^2$. The one-plane pressure argument in (17)–(18) of the cited source applies at this positive mass itself. The pointwise upper Pfaffian bound $(m+8)^{6V}$, the lower partition bound $(1+m)^{6V}Z_{\rm gauge}$, and the pure-gauge one-plane comparison bound the tilted partition ratio by $2^{39V/2}$. Jensen's inequality and translation invariance give $\mathbb E[1-\operatorname{tr}_{\mathbf2} U_p/2]\le39\log(2)/\beta$ in each orientation. For eigenvalues $e^{\pm i\varphi}$ of $U_p$, $b_p^2=4\sin^2\varphi\le8(1-\cos\varphi)$. Consequently
$$
\boxed{\ \|G_U-T_U\|_{s,2;\nu_m}\le C_s\sqrt{78\log 2}\,g.\ } \tag{2}
$$
This bound is uniform in the allowed volume and positive mass and has a large explicit prefactor. For adjoint-flat fields, (1) gives equality of the kernels at every allowed mass, including backgrounds with nontrivial holonomy.

Equation (2) measures the lifted first-block propagator under the stated original law. Application to the W5 conditional gauge law with a small right-hand side requires a plaquette moment bound for that law. Connected correlations, the scalar reweighting, derivatives of the complete source coefficients, the critical mass and iterated Ward identities remain separate obligations.

## Reproduction

From this directory run **python3 -I -B verify.py**. The standard-library checker uses integer adjoint matrices on a thermal $3^4$ torus and a finite test kernel. It checks the lifted product residual, including the actual pin paths, winding and both path orders. The infinite-cover inverse and the volume-uniform bounds are established by the argument above.
