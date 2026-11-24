# A signed joint electric-plaquette transform at every vanishing Wilson mass

OpenAI Codex for Li Botao. In the original cubic thermal Wilson–Majorana theory let $g^2=K/\log N$, $\beta=4/g^2$ and $m_N\to0$ be any real sequence. Choose a fixed finite set $X$ of distinct temporal plaquettes across one slab and parameters $0\le u_P<1/96$. Put $Y_P=\beta(1-\operatorname{tr}_{\bf2}U_P/2)$. In the original signed normalization,
$$
 \lim_{N\to\infty}\left\langle\exp\!\left(\sum_{P\in X}u_PY_P\right)\right\rangle_{m_N}
 =\det(I-C_X\operatorname{diag}(u_P))^{-3/2},                     \tag{1}
$$
where $C_X$ is the restriction to those faces of the orthogonal exact-curl projection on $\mathbb Z^4$. For a single plaquette the answer is $(1-u/2)^{-3/2}$. Equation (1) concerns the stated signed transform of genuine electric plaquettes, also at $m_N=-b_1g^2$ with any $b_1>0$.

## A positive electric source at both signs

In the [physical electric convolution](temporal_plaquette_transfer.md), multiplying one plaquette by $e^{uY}$ lowers its stiffness to $(1-u)\beta$ while retaining the Wilson additive constants. Its relative operator $D_P$ has positive eigenvalues and norm at most $(1-u)^{-3/2}$ by the one-link Bessel comparison. On one copy $X$ the relative operator $D_X=\prod_{P\in X}D_P$ is positive and bounded by a fixed $M_X$. In each slab take disjoint spatial translates of $X$, and repeat the same mask in every slab. Choose those translates on a fixed sufficiently sparse spatial subgrid and away from the boundaries of the spatial boxes in the [pure pressure comparison](pure_su2_pressure_ratio.md). The asymptotic density $p>0$ of the mask per site exists: within each box place the fixed grid spacing anew, discarding only a fixed boundary strip. The shape and spacing are independent of $N$. Every marked set is wholly internal in a spacetime box or wholly crossing a temporal box boundary. Write $p_N$ for the exact density.

Multiply each entire marked set's kernel by the physical link function $1+v\exp(\sum_X u_PY_P)$. Its relative operator is $I+vD_X$. Disjoint face sets make the full electric kernel the product of these factors times $K_\beta$. In particular it is a positive gauge-invariant operator for $|v|<1/(2M_X)$, even when a pointwise kernel value is negative. Use the true positive transfer for this source; differentiation at $v=0$ of its log partition divided by $V$ gives $p_N$ times the signed expectation on the left of (1).

This normalized logarithm has second derivative bounded below independently of $N$. At a fixed $v$ the commuting relative electric multipliers have first log derivative $H=\sum_X D_X(I+vD_X)^{-1}$ and second log derivative bounded below by $-4M_X^2$ times the number of marked sets per slab. Here the sums are over the disjoint masks of this one slab. The positive tangent kernel obtained by inserting $e^{tH}$ has convex log thermal trace by Schatten interpolation, just as in the [spatial source proof](signed_spatial_gluino_bilinear.md). At the tangent point the kernels and their first derivatives coincide. Comparing the single second derivatives in the $N$th trace power, the latter log curvature changes by at most the above cost times $N$ in the downward direction, since it is tested against a positive transfer power. Division by $V$ proves the claim.

## Upper pressure from a positive majorant

For real $a$ use $|1+a|\le1+a+a^2$. For each marked set use the majorant $Q_v(H)=1+v e^H+v^2e^{2H}$ at $H=\sum_X u_PY_P$. It is at least $3/4$. Since the sets are disjoint, $\prod Q_v\le C^V e^{2u_{\max}\beta E}$ with $E$ the full unweighted Wilson energy. Under the positive law with density $|P_{m_N}|e^{-\beta E}\prod Q_v$ the expected $E/V$ is $O(1/\beta)$. In fact the normalization is at least $(3/4)^V Z_{m_N}(\beta)$; replacing $e^{-\beta E}$ by $e^{-\beta E/2}$ in the numerator costs at most $e^{CV}Z_{\rm g}((1/2-2u_{\max})\beta)$ by the norm bound on the Pfaffian. The pure pressure comparison and the original signed lower pressure bound then give the energy estimate by Jensen. Spatial translation symmetry of this auxiliary mask is unnecessary: every fixed word's *spatially and temporally averaged* filling encounters each plaquette at most a bounded number of times.

The [clipped trace logarithm and entropy bound](fermion_pressure_comparison.md) therefore bounds the limsup of its fermionic pressure contribution by the same free massless constant as for the source-free signed vacuum. Specifically the logarithm of the integral with $|P_{m_N}|$ minus that of its pure $Q_v$ reference is bounded above by the auxiliary absolute expectation of $\log|P_{m_N}|$. Its clipped per-site trace converges to the free clipped integral by the averaged word estimate. Letting the clipping threshold tend to zero gives the bound. Thus a pure $Q_v$ pressure upper bound relative to the original pure vacuum also upper-bounds the limsup of the corresponding physical signed log ratio per site, with equality at $v=0$.

## Gaussian pressure slope for the electric source

Use the same open boxes in the numerator and in the unmarked lower denominator of the [pure comparison](pure_su2_pressure_ratio.md). A completely crossing marked set has its $Q_v$ bounded after retaining its own Wilson plaquette weights by $1+|v|+v^2$; dropping the other crossing weights costs nothing. There are $O(V/b)$ crossing marks for box scale $b$. In each box the full majorant times the Wilson weight is at most $C^{|Q|}e^{-(1-2u_{\max})\beta E_Q}$. Thus the large-energy tail is still negligible on increasing the fixed cutoff constant. In the small-link chart each face's $Y_P$ differs from $|(dX)_P|^2/2$ by $C\beta R^3=o(1)$ with the exponential-coordinate radius $R$ of the pure proof. Since $|(\log Q_v)'(H)|$ is bounded by a numerical constant uniformly in $v,H$, the total log error from this replacement is $o(V)$. The same Haar and Wilson Gaussian comparisons apply. The Gaussian expectation of the product has lower bound $(3/4)^V$, sufficient to absorb the discarded tail.

For disjoint marked blocks of Gaussian face variables let $C_i$ denote a block covariance for one color inside its open box. Then $I/24\le C_i\le I$. The upper bound follows from the curl projection. For the lower bound give the spatial links of one time endpoint of this slab arbitrary values on the selected bonds, all others zero. Their Maxwell curl restricts to the prescribed electric values on that marked set up to a common sign. Its squared norm on *all* internal faces is at most 24 times the squared norm of the chosen values, by four edges per plaquette and at most six plaquettes per link. Fixing a tree by an additive gauge shift preserves the curl. Pairing this prescribed exact curl against each vector supported on the marked set gives the asserted lower Rayleigh bound. The three colors tensor with identity.

The full joint covariance $C$ of the disjoint blocks is at most $I$, hence $C\le24\operatorname{diag}(C_i)$. Gaussian Hölder gives for nonnegative block functions $f_i$
$$
 \mathbb E\prod_i f_i(Z_i)\le\prod_i(\mathbb E f_i(Z_i)^{24})^{1/24}.
$$
For a direct proof first use smooth bounded positive functions. Set $w_i(t,x)=24^{-1}\log\mathbb E[f_i(x+\sqrt{1-t}\,Z_i)^{24}]$. The heat equation and differentiation of $\mathbb E\exp[\sum_i w_i(t,\sqrt t Z_i)]$ cancel all individual Hessians, leaving one half the weighted gradient quadratic form with matrix $C-24\operatorname{diag}(C_i)\le0$. Evaluating at zero and one proves the bound, with truncation and approximation for the displayed functions.

Take $f_i=Q_v(\sum_P u_P|Z_P|^2/2)$. Its 24th power is a polynomial of degree 48 in $v e^{\sum_P u_P|Z_P|^2/2}$. All coefficients have uniformly bounded expectations because $48u_{\max}<1$, all block covariance eigenvalues are at most one and their dimension is fixed. The logarithmic upper bound per marked copy is consequently $v\mathbb E e^{\sum_P u_P|Z_P|^2/2}+O_X(v^2)$, uniformly for either sign near zero. The averaged Gaussian expectations tend to the infinite Maxwell expectation times the density $p$: first truncate the exponential at fixed radius and use the open-box/periodic Hilbert–Schmidt coupling from the [spatial curvature law](signed_spatial_curvature_law.md). Uniform higher Gaussian moments remove the truncation. The deleted boundary proportion tends to zero. Determinants and Haar prefactors cancel against the original denominator. The source pressure upper slope is thus $p v\mathbb E_{\rm Maxwell} e^{\sum_Pu_P|Z_P|^2/2}+O_X(v^2)+o(1)$.

Use the semiconvex pressure secants at both $v$ and $-v$, then send $v$ to zero. Since $p_N\to p>0$, the physical derivative is exactly the indicated Maxwell expectation in the limit. Evaluating the three independent finite-dimensional Gaussian quadratic transforms proves (1).

## Gauge-invariant electric representation distribution

On the very same slab let $d_P$ be the representation dimension of each marked electric convolution. Their mutually commuting spectral projections preserve the gauge-invariant space, so their joint distribution in the [electric thermal state](physical_running_pressure.md) is a probability with the original signed denominator. The vector $(d_P^2/\beta)_{P\in X}$ converges weakly to the squared three-color norms of a Gaussian array with one-color covariance $I-C_X$. In particular each single bond has limiting squared-dimension law of shape $3/2$ and scale one in the gamma convention, with Laplace transform $(1+s)^{-3/2}$.

Indeed (6) of the pressure bound gives tightness: for each fixed $A>0$, on $d>A\sqrt\beta$ the random energy $\sqrt{1+[d/(2\beta)]^2}-1$ is at least $cA^2/\beta$ at sufficiently large $\beta$, while its expectation is at most $C/\beta$. Thus the limsup of the probability is at most $C/A^2$. The Bessel cosine integral, after setting $z=\sqrt x\,\theta$, yields
$$
 e^{-x}I_d(x)=(2\pi x)^{-1/2}
          \big[e^{-d^2/(2x)}+o(1)\big]
$$
with uniform absolute error inside the brackets for all integer $d$: the Gaussian approximation to $e^{x(\cos(z/\sqrt x)-1)}$ converges in $L^1(dz)$ by a fixed Gaussian majorant, and $|\cos(dz/\sqrt x)|\le1$. For $d\le A\sqrt\beta$ the leading terms are bounded below uniformly when $x=\beta$ or $(1-u)\beta$. Consequently the relative eigenvalue of $D_P$ on these dimensions equals
$$
 (1-u_P)^{-3/2}
   \exp\!\left[-\frac{u_P}{2(1-u_P)}\frac{d_P^2}{\beta}\right]+o(1).
$$
The global operator bound on $D_P$ and the joint tightness allow $A\to\infty$. The exact spectral expectation of $\prod_P D_P$ equals (1). Writing $U=\operatorname{diag}(u_P)$ and $S=U(I-U)^{-1}/2$, every subsequential limiting positive law therefore has joint Laplace transform
$$
 \left[\frac{\det(I-C_XU)}{\det(I-U)}\right]^{-3/2}
             =\det[I+2(I-C_X)S]^{-3/2}.
$$
This is the transform of the stated squared norms, including correlated bond labels and three independent colors. Equality on a nonempty open cube of positive diagonal parameters determines a probability on the positive orthant, by analyticity in each right half-plane and uniqueness of the Laplace transform. This yields the asserted probability weak limit for all $m_N\to0$.
