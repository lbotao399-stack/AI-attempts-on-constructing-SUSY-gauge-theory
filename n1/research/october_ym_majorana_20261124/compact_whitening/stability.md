# Compact whitening on a hard collar

Human operator Li Botao. Derivation by OpenAI Codex, 24 November 2026. Use the first Wilson–Majorana block on the coupled domain (3) of the [zero-centered staircase proof](../../stage40_locality_20261124/background/zero_centered_compact_support.md). The following estimates use a coarse-covariant, finite-range analytic group diffeomorphism $\Phi_V$ of the nonforest links, fixing the identity array. Write $L\ge1$ for its volume-uniform bi-Lipschitz constant in the product Riemannian distance, with the component metric in Pauli logarithm units. The rank bound below uses left-invariant frames. The assumed compact rooted Jacobian atoms are obtained from the constituent near-identity maps. All bounds can be taken after fixing their finite ranges and approximation degree, before the volume.

## Exact Haar variables and real coercivity

Set $U_e=E_e(V)\Phi_V(W)_e$ in tree gauge. Every forest orbit Haar variable remains independent and integrated. Use $W_e=\exp(i g\phi_e\cdot\sigma/2)$ in the **input** coordinates only. Their Haar factors, with the common constant retained outside, are

$$
 \prod_e \left[\frac{\sin(g|\phi_e|/2)}{g|\phi_e|/2}\right]^2
       \mathbf1_{g|\phi_e|\le2\pi}.
$$

The compact boundary is independent of $V$. Each real factor is between zero and one. On a good cell it is strictly positive for $gr<2\pi$, with an analytic logarithm at zero. In output estimates write $u_e$ for a real principal Pauli logarithm of $\Phi_V(W)_e$. Only its length appears, including at the exceptional point $-I$. The product geodesic length and the inverse Lipschitz estimate give

$$
 \sum_e|u_e|^2\ge L^{-2}g^2\sum_y|\phi_y|^2 .
$$

If the map bound uses product chord distance, replace $L$ here by $\pi L/2$ using $2\sin(d/2)\ge2d/\pi$ for $0\le d\le\pi$ in the corresponding geodesic units.

Extend a configuration on a full bad collar $\Gamma$ by $W_e=I$ outside it. Let $m_\Gamma$ count output nonforest links whose input neighborhood meets $\Gamma$; $m_\Gamma\le C_N|\Gamma|$ for a finite geometry constant $C_N$. Every other output is identity. For $\mathcal H=\mathcal S-g^2\log\mathcal W_f$, the source proof's (11) bounds the actual gauge action and the entire lifted fine Pfaffian together. Write $h=F\delta+124416g^2$. Using the three real components per link gives

$$
 \frac{\mathcal H(E\Phi_V(W);V)-\mathcal H(E;V)}{g^2}
 \ge\frac{c}{2g^2}\sum_e|u_e|^2-\frac{3m_\Gamma h^2}{2cg^2}
 \ge\frac{c}{2L^2}\sum_{y\in\Gamma}|\phi_y|^2
   -\frac{3C_N(F+124416)^2g^2}{2c}|\Gamma|.                    \tag{1}
$$

Here $E=E(V)$ and $c=1/(30672\pi^2)$. The condition $\delta\le g^2$ is used in the second inequality. Reduce $g$ so the last cost is at most $|\Gamma|$. This is a positive interval for each fixed geometric choice. The estimate covers every original compact field reached by the diffeomorphism, without changing its physical weight.

Let $J_V(W)>0$ denote the determinant of $D\Phi_V(W)$ in left trivializations. The positive sign follows by orientation for the near-identity layers. At real $V$ the matrices $D\Phi_V(W)$ and $D\Phi_V(I)$ have identical rows on every output whose neighborhood misses $\Gamma$. Their singular values lie in $[L^{-1},L]$. The product of the former with the inverse of the latter differs from identity by rank at most $3m_\Gamma$ and has norm at most $L^2$. At most $3m_\Gamma$ eigenvalues differ from one, counted algebraically, since its identity eigenspace has codimension at most that rank. The same argument for the reciprocal gives

$$
 |\log[J_V(W)/J_V(I)]|\le 6m_\Gamma\log L.                       \tag{2}
$$

The exact external factor $J_V(I)$ is retained at **each** coarse field. Alternatively its relative logarithm is the sum of the individual compact real Jacobian atoms subtracted at $W=I$. If their uniform compact rooted sum is $J_{\rm Jac}$, only output/input supports meeting $\Gamma$ contribute after the subtraction, bounding the difference by $2J_{\rm Jac}|\Gamma|$ in input-cell support conventions.

## Uniform complex variation on a localized input

Fix a real $V_0$ in the domain and vary every coarse link in its Pauli chart with common radius $\rho$. Freeze the input $W$ and its real Haar variables. For fixed $N$ and the fixed number of layers, the forward and inverse **group elements** $U_e(V,W)$ have finite coarse supports of uniformly bounded cardinality. Their nonconstant coefficient norms tend uniformly to zero with $\rho$ over all real $V_0,W$, by the explicit analytic maps on these compact finite neighborhoods. For example, Cauchy's estimate at a common local outer radius $s_0$ in $d_N$ coordinates with supremum $M_N$ gives $M_N[(1-\rho/s_0)^{-d_N}-1]$. This uses uniform analyticity of the actual finite local formulas. Real bi-Lipschitz estimates alone would not supply this assertion. Enlarge this common small modulus $d(\rho)$ to cover also $V_e,V_e^{-1}$; then $d(\rho)\to0$. Each is unitary at zero increment.

For the finitely supported Wilson plaquette differences the log-weight variation is at most $\beta[(1+d)^4-1]$ per plaquette. Each normalized kernel numerator uses at most twenty factors, and its 81-path average uses at most nineteen. With $t=4\kappa/g^2$, the relative denominator is the expectation, under its real normalized Haar kernel at $M(0)$, of $\exp[(t/2)\operatorname{tr}Y^{-1}(M(z)-M(0))]$. Thus the kernel log changes with full Taylor norm at most

$$
 t[(1+d)^{20}-1]-
 \log\!\left(2-\exp\{t[(1+d)^{19}-1]\}\right)                 \tag{3}
$$

when the logarithm's argument is positive. This includes $M(0)=0$.

Use the [original compact scalar and source atoms](../../stage40_followup_20261124/compact/global_compact_sources_and_surgery.md) for the fine Majorana density. At an arbitrary compact fine-link center the left multiplier $U_e(z)U_e(0)^{-1}$ differs from identity by norm at most $d$. Its local principal log near identity has coefficient norm at most $-\log(1-d)$, and each Pauli component is bounded by $-2\log(1-d)$ by taking its Pauli trace. If $s$ is the source theorem's positive compact fine-link radius, substitution bounds the nonconstant-in-coarse part of any atom by $[-2\log(1-d)/s]$ times its complete old compact coefficient norm when that ratio is at most one. The estimate includes all retained components at radius two and canonical original sources at their inherited radii. The group Jacobian logarithm may be treated directly with its own compact joint atoms: at an outer radius $s_J(N)>0$, reducing to $\rho\le s_J$ bounds the nonconstant coarse part by $\rho/s_J$ times their full rooted sum.

Each output atom is now declared on the union of the true input and coarse neighborhoods of its arguments and all endpoints. For fixed map range an output support $Y$ enlarges to at most $v_N|Y|$ cells, with bounded root multiplicity. Choose $3b v_N$ within the available original compact support exponent; use the corresponding enlarged ranges also in the short/long split. Include both the output at $W$ and at the identity array in the same declaration. The preceding local bounds and (3) give a transformed input-rooted sum $D_N(g,\rho)$ for all **nonconstant coarse** scalar atom differences at arbitrary real $W$, with $D_N(g,\rho)\to0$ as $\rho\downarrow0$ for the chosen $g,N$. For example this is the sum of (3) times the finite weighted kernel count, the plaquette bound times its finite weighted count, the transformed compact Pfaffian bound times $-2\log(1-d)/s$, and the transformed Jacobian bound times $\rho/s_J$. The constants are volume independent. Reduce $\rho>0$ until $2D_N(g,\rho)\le1$.

Subtract **each atom at $W=I$ for the same complex coarse argument**. Terms from supports disjoint from the extended collar then cancel identically, in every coarse degree. In particular for the restricted scalar density, including its exact group Jacobian, its Taylor norm is bounded by its value at $V_0$ times $e^{|\Gamma|}$: the exponent's nonconstant part has norm at most $2D_N(g,\rho)|\Gamma|$. This is an estimate on the absolute Taylor series, stronger than a pointwise bound on its real part. The strictly positive base used for this comparison is the compact physical scalar before its separate input Haar indicator, which is kept real and may vanish. The external staircase values, including their extensive scalar logarithms, cancel only in this *relative* bound.

## Omitted factors and integration

Apply the original exact hard-component construction in the input variables. The Gaussian identity writes the relative scalar action as $\sum_y|\phi_y|^2/2$ plus its exact potentials; the residual finite-range quadratic, including all diagonal terms, belongs to the latter. No Haar logarithm on a bad input is needed. If the scalar potential sum omitted from a collar consists of short supports missing its bad centers and of the globally small long tails, its complete norm on the zero extension is at most $(\epsilon_{\rm s}+\epsilon_{\rm l})|\Gamma|$. Indeed every omitted short support has all its variables good, even if some are in $\Gamma$; every long term uses its full compact norm. For either kind the vacuum subtraction at identical $V$ forces any surviving support to meet $\Gamma$. This argument applies to the actual subtracted trace-log Jacobian tails as well as the Pfaffian tails. Arbitrary long terms of uncontrolled norm cannot be omitted using (1) alone. The long-tail budget and the good smallness of any new compact-map nonlinear terms must be supplied by the whitening atom and Taylor estimates. Their fixed finite support and analyticity suffice for their weak-coupling smallness when their scaled lower-order terms and finite residual quadratic have been accounted for.

Put $a_*=c/(2L^2)$. For an exact bad-center component $B$ and collar $\Gamma=\Gamma_B$, (1)–(3) and the omitted potentials give its integrated majorant

$$
 \|\nu_B^{\rm decorated}\|
 \le e^{K_N|B|}
 \left[2 e^{\,2+6C_N\log L+\epsilon_{\rm s}+\epsilon_{\rm l}}
                 a_*^{-366}\right]^{|\Gamma_B|}
 e^{-a_* r^2|B|/2}.                                             \tag{4}
$$

Here $K_N$ bounds the full short source decorations touching bad centers by $e^{K_N|B|}$, using the uniform compact source norms after the finite range substitution; the original fixed short/long source split then retains every higher coefficient. The factor $2^{|\Gamma|}$ uses the standard normalized good-Gaussian probability $p_r\ge1/2$ for $r^2\ge2928$. Half of $a_*$ pays for all bad centers and the other half gives the normalized Gaussian integral $a_*^{-366}$ per 732-dimensional cell. The $2$ in the exponent pays one unit from the real linear force and one from the complete complex variation. The input Haar factors are bounded by one including outside their principal ball. If an omitted one sees only good variables, its exact short factor is retained in the ordinary good expansion.

Taking $|\Gamma_B|\le n_N|B|$, the usual connected-center counting gives an elementary budget $b/8$ once

$$
 \frac{a_*r^2}{2}\ge K_N+n_N[\log2+2+6C_N\log L+
 \epsilon_{\rm s}+\epsilon_{\rm l}+366\log(1/a_*)+3b]
 +\log(2\Delta_N^2+16n_N/b).
$$

Real $C_N$ counts output rows per input cell and may conservatively be taken to be 244 times the volume of the map-range cell ball. Hence this extra real cost is polynomial when the ranges are polynomial in $N$, and the complex radius may be reduced after $N$ and $g$ have been fixed. Formula (4) supplies the collar step. The approximation, localized determinant atom construction, and ordered choice controlling the complete real good/long budgets are independent inputs to a full one-step theorem.

## Fixed curvature rectangle with a finite-range classical center

Replace $E(V)$ in the outer center by the fine tree configuration $E(V)\exp(i v_k(V)\cdot\sigma/2)$, with a **real finite-range analytic** classical iterate satisfying $\|\mathcal S'(v_k)\|_\infty\le A g^2$. Assume the rectangle includes the bounds $\|v_k\|_\infty\le1/1920$ and

$$
 C_{\rm shift}\|v_k\|_\infty+432\delta+g^2 A_2/2
 \le 1/(30672\pi^2)
$$

from the [global curved relative-action argument, (11), (13), (19), (20), (25)](../../stage40_followup_20261124/integration/curved_relative_stability.md). For the principal coordinates $u$ of the output relative to $E$, take $w=u-v_k$ in these real estimates only. They satisfy $|w_e|<3\pi$, even at the compact boundary. These cited second-order remainder estimates apply at each such $v_k$ before using stationarity; the only use of the stationary equation in the source's (26) was cancellation of the remaining linear term. Thus, with $c=1/(30672\pi^2)$,

$$
 \mathcal H(u)-\mathcal H(v_k)
 \ge c\sum_e|w_e|^2+\mathcal H'(v_k)w,
 \qquad \|\mathcal H'(v_k)\|_\infty\le (A+124416)g^2 .
$$

Only output rows whose input neighborhoods meet $\Gamma$ can have $w_e\ne0$. The Pauli exponential is nonexpanding from its Euclidean Lie algebra in the matching intrinsic group metric: integrate the Duhamel derivative along the straight segment between $v_{k,e}$ and $u_e$ and use the invariance of the inner product under conjugation. Hence $|w_e|$ bounds the distance from $\exp(i v_{k,e}\cdot\sigma/2)$ to its product with $\Phi_V(W)_e$. Summing and applying Young's inequality **before** the metric comparison gives

$$
 \frac{\mathcal H(u)-\mathcal H(v_k)}{g^2}
 \ge\frac{c}{2L^2}\sum_{y\in\Gamma}|\phi_y|^2
       -\frac{3C_N(A+124416)^2g^2}{2c}|\Gamma| .                 \tag{5}
$$

This proves (1)'s replacement on the fixed rectangle. No inverse estimate on a global logarithm is needed. Left-translation by the center preserves Haar measure, so (2) is unchanged. For the complex estimates the local variations of $E\exp(i v_k\cdot\sigma/2)\Phi_V(W)$ and its inverse obey the same finite-neighborhood Cauchy argument at each fixed $g$. Enlarge the neighborhoods by the finite range of the iterate, and choose $\rho(g)>0$ after this enlargement. Relative atom subtractions now use the same $v_k(V)$ on both sides for *each* complex coarse argument. Thus (3)–(4) and the omitted-support argument persist. If the combined ranges are polynomial in $1+\log(1/g)$, the error term in (5) costs at most one unit per collar cell for all sufficiently small $g$.

For the separate good-field expansion use group coordinates *relative to the shifted center*. For small $\xi$ write $u(\xi)$ for the Pauli coordinate of $\exp(i v_k\cdot\sigma/2)\exp(i\xi\cdot\sigma/2)$ near $v_k$ on each fine link. With $D$ denoting coordinate differentiation, the classical Hessian to approximate before applying group whitening is

$$
 D^2(\mathcal S\circ u)(0)[h,l]
 =\mathcal S''(v_k)[Du(0)h,Du(0)l]
     +\mathcal S'(v_k)D^2u(0)[h,l].
$$

Composing this group-coordinate action with the local group map multiplies the first Hessian by the two derivatives of $\Phi_V$ and adds the residual group force times its second derivative in the input coordinates. The latter force is bounded by a constant times $g^2$. On the good set the bounded compact-rooted second derivative of the chosen map determines the additional quadratic cost; it must be included in the good-field budget. Approximating the unshifted additive Hessian alone can leave an error of order $\|v_k\|_\infty$ even as $g$ goes to zero. Formula (5) itself needs only the real lower Lipschitz metric bound and the displayed first-derivative residual.
