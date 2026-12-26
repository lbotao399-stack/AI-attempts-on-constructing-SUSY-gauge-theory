# A separated minor for the two physical odd sources

Local proof candidate for [Issue 908](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/908), task **overlap-d01-2-opposite-weyl-20261226**, route **adjoint_overlap**, D01.2. The only new files are under **n1/research/overlap_d01_2_opposite_weyl_20261226/resolution/**. The open estimate is the signed low part of the opposite-Weyl propagator between the two fully normalized sources, at fixed physical window before shrinking it. Renko6626, operator. OpenAI Codex (GPT-6), derivation and checks. 26 December 2026 UTC. Independent review pending. The requested Astra subversion and reasoning setting are not independently identifiable from this session.

Use [the packet](../README.md), [rows](../physical_rows.md) and [quartet](../quartet.md) at **079339529779ab770110616d52090df86fe9531e**. Except for the explicitly identified 26 December files in §6, all relative links to the adjoint overlap notes use **2ceab7367bc3dd79ec7c26d7ad9fa9b5a3629250**. The integration-base catalog and obstructions blobs are **b17a8cd3d6bfb34bf04ecc0d48f3d94deecbc5c1** and **4e008553e54a4c08b4bd954c8d611ed60b26c4ab**. A second read at main **47d5c0047f686908c57dbeb2d88c2a7cf6c2d584** includes the [actual criterion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/47d5c0047f686908c57dbeb2d88c2a7cf6c2d584/n1/milestones/catalog.md#L7517-L7535). In particular the [common sequence](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/47d5c0047f686908c57dbeb2d88c2a7cf6c2d584/n1/research/overlap_adjoint_20261205/overlap_order_common_dec26.md), [higher marks](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/47d5c0047f686908c57dbeb2d88c2a7cf6c2d584/n1/research/overlap_adjoint_20261205/overlap_order_marks_dec26.md) and [equation scope §6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/47d5c0047f686908c57dbeb2d88c2a7cf6c2d584/n1/research/overlap_adjoint_20261205/overlap_field_equations_dec26.md) concern unfiltered marks or contacts. I use no differentiation through a moving spectral projection or clipping predicate, no results of open PR 600, and no change of scheme from these later papers.

## 1. Result

Take the single fitted law of [the packet, one law](../README.md). In particular $d=3^i$ is fixed, $a=(n_0 L^N)^{-1}$, $n=d/a$, $y=x_N\asymp1+N\asymp\beta_{\rm bare}$, all four spin signs negative. Use the compact plaquette product $W_\beta$, all gauge components, and the actual joint conditional law for any auxiliary variables in $d\mu$. The one adjoint Majorana has $D=(1+\Gamma\operatorname{sign}H)/2$, $C=-J_{\rm spin}\Gamma$, $p_0=\operatorname{Pf}(CD)$, $\mathcal Z=\int p_0\,d\mu$ and $d\mathbb P_0=p_0\,d\mu/\mathcal Z$. Keep the calibrated fit including its Ward choice, at zero bare mass. Write $Q$ for a varying fixed polynomial in $1+y$, with constants allowed to depend on the fixed period, testing norms, resolutions and positive separations. Statements hold after the fixed-period delays. All underlying marked estimates and their November hypotheses are inputs.

For one basic current use precisely
$$
 X=\frac{\sqrt a}{g}\sum_{v,p,\alpha}f(av)\,(A_N b)_{p\alpha}
                  F_p(v)\cdot e_{v,\alpha},\qquad
 A_N=L^{-7N/2}\frac{t_0 g}{t_N(2/\sqrt{x_*})}C^{\rm odd}_{N,0}.
$$
Here $e$ selects the color triplet, $F_p$ is the four-leaf clover, $g=2/\sqrt{\beta_{\rm bare}}$, $b$ is bounded in reference units and the profile is smooth with the prescribed spin transitions. See [insertions (1)](../../overlap_adjoint_20261205/overlap_division_insertions_dec24.md) and [inverse (6)](../../overlap_adjoint_20261205/overlap_division_inverse_dec24.md). Take any bounded finite sum, including the gamma contractions. Split by chirality. The charge modulo four gives the two odd blocks separately by [charge §1](../../overlap_adjoint_20261205/overlap_charged_charge_dec25.md), since $+1$ and $-1$ differ modulo four. Take $X$ positive and $Y$ negative with positively separated physical supports. The exchange of signs works in the same way. No factor $a^{3/2}$ is added to either current.

Set $K=D^{-1}-1$ on $p_0>0$ and use source order. For $0<u\le1/2$ let $m(c)$ vanish above $u$, with $|m|\le1$ and $|c m'(c)|\le M$ on the positive axis, piecewise $C^1$ and continuous there. The profile may depend on every link and history. The physical low reading with any additional spectator $|S|\le1$ is
$$
 \mathbb E_0 S\,X m(|D|)K C^{-1}Y^T .
$$
The undivided coefficient is used before passing to this formula. The two slots give zero on singular draws. The estimates below are for the expectation of the modulus of the filtered sum, including the pointwise supremum over these profiles. With $\varepsilon=10^{-9}$,
$$
 \boxed{\displaystyle
 \mathbb E_0\sup_m|X m(|D|)K C^{-1}Y^T|
 \ \le\ Q\left[u a^{-2.02}+(1+M)u^2a^{-4.02-2\varepsilon}\right].}       \tag{1}
$$
In particular **the entire smooth bottom through $u=a^{2.02+\xi}$ costs $o(1)$ for every fixed $\xi>0$**, with no exclusion in field space. The same holds for the sum of the absolute values of dyadic smooth bands of bounded overlap there. Choose the phases of their scalar readings after observation and rescale the sum by a fixed constant. The old current estimate [bottom (2)](../../overlap_adjoint_20261205/overlap_spectrum_bottom_dec25.md) alone required exponent above $3.02$. Use the smaller of (1) and that estimate. At fixed $u=a\delta$ the old estimate on the full sum is still better. The new gain concerns the lower part of the intermediate problem. For arbitrary sharp subpartitions (13b) gives exponent above $2.34$. For almost every fixed relative sharp endpoint (13c) gives exponent above $2.02$. A separate improvement at *fixed* $\delta$ applies to the individual spatial components in §4.

The proof has two signed operations. It keeps a charged collision in a separated four-slot coefficient and uses a single undivided eight-slot coefficient to pay for a determinant. This avoids the product of divided inverse moments. It needs no small-field tube, angular taper, or identification of a first moment with the divergent sixth moment.

## 2. A separated raw four-slot bound

Let $q=q_N=a^4\|C^{\rm ch}_{N,0}\|/h^2$. The input [running witness, Lemma 1, Theorem 1 and §2](../../overlap_adjoint_20261205/overlap_running_witness_dec25.md) (blob **fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**) gives, by inversion of its two charged eigenvalues,
$$
 \|L^{-3(t-s)} C^{\rm ch}_{t,s}\|\le C(1+s)/(1+t),\quad
 \operatorname{cond}(C^{\rm ch}_{t,s})\le C,\qquad q\asymp a/(1+N).       \tag{2}
$$
Indeed the product of the scalar eigenvalues is comparable to $\beta_t/\beta_s$ and the ratio of the two products is bounded in both directions. This is the four-sign result. We do not import the thermal mass Ward reading. For marked bounds use [AP hierarchy §1, items 1–3](../../overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md) with its stated delay and scope.

Write $P(F,G)$ for the nonnegative raw centered complete pairs of [square (1)](../../overlap_adjoint_20261205/overlap_division_square_dec24.md), including both chiral signs. A coordinate insertion $M_\tau(\psi)$ is $q$ times the corresponding signed complete line summed over sites with nonnegative smooth profile $\psi$ and over three colors, chirality $\tau$. Use the same notation for inserting this even direction in a product. It is one physical mark with bounded reference vector, by (2) and [positive §1](../../overlap_adjoint_20261205/overlap_window_positive_dec25.md). There is no linear scalar by charge. On separated supports the raw product of two such marks has normalized integral bounded by a constant for either choice of signs. Every two-label preimage uses the same site and every nonlinear scalar subtraction uses jets on the total diagonal, by [collision (6)–(9)](../../overlap_adjoint_20261205/overlap_division_collision_dec24.md) and [scalar §§2–4](../../overlap_adjoint_20261205/overlap_division_scalar_dec24.md). Now use [density (1)–(3)](../../overlap_adjoint_20261205/overlap_mixed_density_dec25.md) at the empty output. Positivity holds even with saturation, so this bounds the absolute integral with arbitrary weights of modulus at most one *inside* the sum over sites, with a common weight on each color sum.

We need the following estimates for the **raw centered** words, before the extra renormalizations in the two copies of one current. Put $H_N=L^{.02N}$.
$$
 \frac1{\mathcal Z}\int P(X,M_\tau(\psi))\,d\mu\le Q H_N,\qquad
 \frac1{\mathcal Z}\int P(X,Y)\,d\mu\le Q H_N^2.                       \tag{3}
$$
Here $P(X,M)$ uses only one complete pair for $M$. The first estimate requires positive distance from the support of $X$. In the second, each of $X,Y$ denotes its whole paired line. This includes the coincident microscopic sites of its two copies. We give details of the price of those coincidences.

For each basic summand take the partner $\bar X J_{\rm spin}$ with its actual conjugate numerical orientation. The clover components and $g$ are real. Express the partner back in physical reference coordinates by inverting $A_N$ on its chirality. The reference size is at most $C H_N$, since both $\|L^{7/2}M_j\|$ and its inverse are bounded by $2\le L^{.01}$ in [inverse §1](../../overlap_adjoint_20261205/overlap_division_inverse_dec24.md). Here $M_j$ denotes the odd transport matrix. No equivariance of a chosen inverse normalization under spin conjugation is required. At level $j$, before the external radii, the original mark has norm at most $C L^{-.49j}$. The partner is bounded by
$$
 C L^{-.49N} L^{.51(N-j)}= C H_N L^{-.51j}.                         \tag{4}
$$
Indeed its fine stencil coordinate has exactly the original size, and its linear solution at $j$ uses the successive $L^4 M_k$ towards the coarse lattice with the uniformly bounded profile column of [tests (4)–(5)](../../overlap_adjoint_20261205/overlap_division_tests_dec24.md). Equivalently multiply $a_j^4 C^{\rm odd}_{j,0}$ by the inverse image of the fine partner. For sums, expand the two labels separately and apply the product bound to each ordered pair. All constants may include the fixed number of summands.

Thus the degree-two forcing of [collision (4)](../../overlap_adjoint_20261205/overlap_division_collision_dec24.md) has norm $\le Q H_N L^{-j}$ by [connected (3)](../../overlap_adjoint_20261205/overlap_division_connected_dec24.md). At fixed degree the estimates are multilinear at zero. The complement after projection has linear factor $\le C L^{1-.9}$ in unweighted degree two by collision §2. The geometric induction from zero at $N$ gives
$\|Q_j\|+\|z_j\|\le Q H_N L^{-j}$, since $C L^{-.9}<1$ by the cited choices. Both odd slots have the same sign. The coordinate $z_j$ has charge two modulo four. Therefore the actual numerical preimage at each fine site in collision (7) satisfies
$$
 \|v_N^o\|\le Q H_N \sum_{j<N} L^{-(N-j)}L^{-j}
       \le Q H_N L^{-N},\qquad \|v_N^o\|/(h^2 q)\le Q H_N .          \tag{5}
$$
Use (2), absorbing $N$ into $Q$. This works root by root. No smooth test bound on the numerical preimage as a function of position has been used.

Denote the two-odd raw paired word by $R_X$, its prescribed correction by $D_X$ including the source sign and $h^{-2}$, and their sum by $U_X$. The correction is a linear combination, at each site, of the two charged complete color sums, with the two tests evaluated there. There is no scalar correction on these two slots by charge. Any correction spanning separated groups vanishes, including in the exponential of subtractions. This leaves exactly $U_X M$ or $U_XU_Y$ in the two renormalized readings. Density bounds these by $C H_N$ and $C H_N^2$ in normalized signed integral by multilinearity and (4). For $D_X M$ use (5), a smooth majorant supported away from $M$, and the two-mark positive bound above. This gives the first bound of (3). For the second, expand
$$
 R_X R_Y=U_XU_Y-D_X R_Y-R_X D_Y-D_XD_Y .
$$
The two mixed terms now use the first bound of (3) by positivity of the raw complete pairs, and the last uses the two-mark bound. This proves (3). In particular $U_X$ itself was never assumed positive.

Select a coordinate projection $P_A$ on a fixed neighborhood $A$ of the support of $X$, and $P_B$ on a neighborhood $B$ of $Y$, with separated closures. Smoothly majorize the complement of $A$ away from $X$ and similarly for $B$. From (3), [rows (1)](../../overlap_adjoint_20261205/overlap_spectrum_rows_dec25.md) and [local (4)](../../overlap_adjoint_20261205/overlap_spectrum_local_dec25.md),
$$
 \mathbb E_0\|X K(1-P_A)\|^2\le Q a^{-1.02},\qquad
 \mathbb E_0|X K C^{-1} Y^T|^2\le Q a^{-.04},\qquad
 \mathbb E_0\|X K\|^2\le Q a^{-3.02}.                               \tag{6}
$$
The second holds also for the whole quaternionic block up to a constant. The last follows from the full positive three-mark bound, as in bottom (2), or from the next section with only one group. Its proof on the AP fit for the present smooth raw stencils uses only the marked inputs spelled out below.

## 3. The eight slots on one draw

Fix nonnegative smooth majorants of the indicators of $A,B$ supported in slightly larger separated neighborhoods. At $A$ insert the two odd labels $X,\bar X J_{\rm spin}$ of positive chirality and a negative signed site pair summed with the first majorant, **without** $q$. At $B$ use $Y,\bar Y J_{\rm spin}$ and the opposite sign, with the second majorant. Let $\mathcal I_8$ be the normalized integral of the product of the four signed complete lines. Pair order is used and the two coordinate sums run independently. Then
$$
                  0\le\mathcal I_8\le Q a^{-6.04}.                   \tag{7}
$$
Here the raw eight-slot product is formed with the original centered letters. No $D_X,D_Y$ terms or scalar subtractions occur in its definition. We estimate it directly.

Give the four odd labels their own exterior variables and the two even labels commuting variables with square zero. A linear odd label has raw stencil cost $\le Q a^{.49}$ per site by inverse (6), including its profile. An even label has cost at most $Q$. Expand all label sets through the six-label coefficient at zero using [connected (1)–(3)](../../overlap_adjoint_20261205/overlap_division_connected_dec24.md) and the support rule of [tests §1](../../overlap_adjoint_20261205/overlap_division_tests_dec24.md). For these smooth clovers the first map is the raw mark step, with the regular and flagged stencil estimates there. Signs of a permuted exterior source are put back in the final coefficient. For a nonempty subset with $p$ odd and $l$ even labels, after $r$ steps from the bare cutoff the nonscalar anchored norm and the **newly extracted** scalar norm are bounded by
$$
 Q_1^{\,2(p+l)-1}a^{.49p} L^{.6(p+2l)r},\qquad 0\le r\le N,          \tag{8}
$$
using a fixed polynomial $Q_1$. Indeed use the induction of [local (2)](../../overlap_adjoint_20261205/overlap_spectrum_local_dec25.md). For odd parity $p+2l\ge1$ and for even nonempty parity $p+2l\ge2$. Thus $CL^{1/2}$ and $CL$ respectively fit half of the scale increase, with the same large radix as there. On a partition into $k\ge2$ input subsets the exponents of $a,L$ add and the exponent on $Q_1$ sums to $2(p+l)-k$. The spare $k-1$ pays the bounded number of partitions at this degree, the second half and $p_s^{k-1}$ of the connected majorant at every step $s=N-r$. This works on shared sites, including terms having several raw slots. It does not iterate extracted scalars through later marked maps.

For a scalar with arguments in just one group, the only allowed nonempty charge is the full $(2,1)$ subset of that group. Indeed $p-2l$ or its negative must vanish modulo four. Its sum over all output anchors and steps is bounded by
$$
 Q a^{.98} n^4\sum_{r=1}^N L^{-(4-2.4)r}\ \le\ Q a^{-3.02}.
$$
For a scalar spanning both groups at scale $s$, use the original support records *before* the sum of scalars. If $k$ is its cover size, the periodic diameter including descendants is at most $C(1+k)b_s a_s$, as in [scalar §2](../../overlap_adjoint_20261205/overlap_division_scalar_dec24.md). A nonzero evaluated term has original argument sites in both groups. Therefore the unused factor $e^{-k}$ in (8) pays $C_{\Delta,m}L^{-ms}$ for any fixed $m$, by $b_s a_s\le C L^{-19s/20}$. This applies to terms long enough to wind as well. It uses the support norm on the entire entry carrying the labels and does not require taking absolute values before its profile summation. After multiplying by $V_0 L^{4s}$ anchors and summing $s$, the cost is at most
$$
 Q a^{.49p} L^{.6(p+2l)N}\ \le\ Q a^{-.11p-1.2l}.
$$
This last bound also holds for each remaining nonscalar increment at level zero, summing over the fixed $V_0$ roots.

Exponentiate the scalar terms and use the packing majorant and the vacuum lower bound exactly as in local §2, at degree at most six. The unmarked price is a fixed-period constant. Disjoint subsets of labels partition the coefficient. If $b=0,1,2$ entire groups are paid as one-group scalars, the remaining price exponent is at most $.11(4-2b)+1.2(2-b)$. The total exponent is at most $3.02b+1.42(2-b)\le6.04$. This proves (7) by the per-draw positivity of square (1). With a single group and the constant profile on the coordinate insertion the same argument uses no separation and gives the last bound of (6). All signed estimates here precede the insertion of any Borel spectator. Positivity then permits arbitrary restrictions and the reduction of the two nonnegative majorants to the indicators of $A,B$.

For the algebra on $p_0>0$, write a quaternionic entry $[f,g]$ for the two-by-two matrix of $K C^{-1}$ on the two paired lines. Its modulus is the Euclidean norm of the first row. At a negative coordinate line $e$ in $A$ and positive coordinate line $h'$ in $B$, put
$$
 U_e=[X,e],\quad V_{h'}=[h',Y],\quad T=[X,Y],\quad
 R_{h'e}=[h',e],\qquad
 d_{eh'}^2=\det_{\mathbb C}
 \begin{pmatrix}U_e&T\\R_{h'e}&V_{h'}\end{pmatrix}.
$$
Move the two complete positive pairs before the two negative pairs. The source Pfaffian sign $(-1)^6$ and the product of the line signs are both positive. Thus $p_0 d_{eh'}^2$ is **exactly** the coefficient selected in (7) there. On singular draws keep the undivided complete-line value, which is nonnegative by square (1). It is omitted only in the resulting upper bound for $\mathbb E_0\sum d_{eh'}^2$. For the two rows in the proof of (9), transposition of a block and changing its sign preserve its modulus, by the skew relation for $KC^{-1}$. This is the same determinant convention as [minors §1](../../overlap_adjoint_20261205/overlap_charged_minors_dec25.md), now with the two physical lines and two independent local probes.

For $U_e\ne0$ the Schur complement gives
$d_{eh'}=|U_e|\,|V_{h'}-R_{h'e}U_e^{-1}T|$. Hence
$$
 |U_e|\,|V_{h'}|\le d_{eh'}+|T|\,|R_{h'e}| .
$$
For $U_e=0$ the left side vanishes. In particular no commutation of quaternionic entries is used. Put $D_*=(\sum_{e,h'}d_{eh'}^2)^{1/2}$ and $R_*=(\sum_{e,h'}|R_{h'e}|^2)^{1/2}$. The counting norm of each propagated row is the sum in quadrature of the quaternionic moduli, using unitarity of $C$. The triangle inequality in the two coordinate labels gives
$$
 \|X K P_A\|\,\|Y K P_B\|\le D_*+|T|R_*,
 \qquad
 \mathbb E_0 D_*^2\le Q a^{-6.04},\qquad
 \mathbb E_0 R_*^2\le C/q^2 .                                      \tag{9}
$$
The last estimate uses the two separated smooth probes of §2. The exceptional product $|T|R_*$ requires only Cauchy–Schwarz **in first moment**, by (6). Squaring the entire left side as if it were bounded by the determinant would be wrong.

## 4. Commutation across the two neighborhoods

For an invertible draw set $W=K^{-1}m(|D|)$ on positive heights strictly below one and zero at one. This is a partial inverse. Normality and $K^TC=CK$ give exactly
$$
 X m(|D|)K C^{-1}Y^T=(XK) W C^{-1}(YK)^T,\qquad
 \|W\|\le 2u.                                                      \tag{10}
$$
Decompose $XK$ at $A$ and $YK$ at $B$ by the two orthogonal site projections used in (6). They commute with $C$. Each term can be integrated separately, allowing spectators inside the spectral sum whenever an absolute height variation is stated. With $P_A,P_B$ called near and their complements far, (6) gives the following bounds by Cauchy–Schwarz.

| Positions of the two intermediate coordinates | Bound for expected absolute height variation through $u$ |
| --- | --- |
| far, far | $Q u a^{-1.02}$ |
| near, far or far, near | $Q u a^{-2.02}$ |

Indeed (10) with an arbitrary phase at each height has the same operator bound. These terms lose respectively $.02$ and $1.02$ spacing powers at $u=a\delta$, including at sharp cuts. The near, near term needs a different estimate.

Choose a real smooth periodic $\phi$ zero on $A$ and one on $B$. Let $H_*=iK$. On its eigenvalues $t$, $W$ acts by
$$
 w(t)=\frac{i}{t}\,m((1+t^2)^{-1/2}),\qquad w(0)=0 .
$$
This function is globally Lipschitz with constant at most $C(1+M)u^2$, since it vanishes for $|t|<\sqrt{1-u^2}/u$ and $|t\,dc/dt|\le c$ for $c=(1+t^2)^{-1/2}$. Comparing the entries of the two commutators on the spectral basis as in [bands (2)](../../overlap_adjoint_20261205/overlap_window_bands_dec25.md) gives
$$
 \|P_A W P_B\|\le
 \min\{2u,\ C(1+M)u^2\|[\phi,K]\|_{\rm HS}\},\qquad
 \mathbb E_0\|[\phi,K]\|_{\rm HS}^2\le Q a^{-2-4\varepsilon}.         \tag{11}
$$
For the last assertion use the two-site positive estimate of [rows (4)](../../overlap_adjoint_20261205/overlap_spectrum_rows_dec25.md) as in [the AP local proof](../local_trace.md). Explicitly take the two complete signed site marks, so the squared entries are bounded in expectation by $Q(1+r)^{-6+4\varepsilon}$ in lattice distance $r$. The difference multiplier costs $C a^2r^2$, and there are $O(n^4(1+r)^3)$ ordered site pairs in the shell. Sum through $n$ to get the displayed bound. Only the pointwise commutator identity from bands is needed. This avoids assuming an AP transfer of its thermal endpoint estimates.

Use the first bound inside the minimum on the $|T|R_*$ term in (9), and the second on $D_*$. Equations (6), (9) and Cauchy–Schwarz yield the near, near contribution
$$
 Q\left[u a^{-1.02}+(1+M)u^2a^{-4.02-2\varepsilon}\right].           \tag{12}
$$
All bounds on the right of (9)–(11) before expectation are simultaneous in $m$. The same proof bounds the expectation of a measurable sup, or its outer expectation by the displayed majorant. This proves (1). It uses the original $K$ throughout. The two intermediate positions are a factorization of the spectral contraction. They are neither new physical insertions nor a change to the support of the external currents.

### Sharp thresholds and arbitrary phases

Write $J(v)$ for the number of positive quartet blocks through $v$ on $p_0>0$, with multiplicities. For fixed $k$ and $v\le R^{-1}$ of [localized marks (15)](../independent_rows/mark_localization.md),
$$
 \mathbb P_0(J(v)\ge k)\le C_{d,k}(v/a^2)^{2k} y^{-k/7}.            \tag{13a}
$$
Indeed at least one $k$-subset of low blocks then supplies at least $p_0[(1-v^2)/v^2]^k$ to the positive all-low coefficient of [the mass product](../independent_rows/polarized_mass.md). Integrate including all singular terms on the upper side. Use (15) with $V^k=(d/a)^{4k}$. The order $k$ is fixed before delay and all coefficients are at the same parameters.

Let $\mathcal V(u)=\mathbb E_0\sum_{0<c\le u}|X E_c K C^{-1}Y^T|$. The phases attaining this norm can be chosen after observation, independently at each distinct height. On $J(2u)<2$ the reading is zero or there is one height in $(0,u]$ and no other through $2u$. Represent that phase by a constant times a smooth cutoff equal to one through $u$ and zero above $2u$. Thus (11) applies with a fixed derivative cost and $2u$ in place of $u$. On the exceptional event use the bound $2u$ on the factor multiplying $D_*$ in (9), then Cauchy–Schwarz with (13a) at $k=2$. All far terms and $|T|R_*$ need no smoothness. For $2u\le\min(R^{-1},1/2)$,
$$
 \boxed{\displaystyle
 \mathcal V(u)\le Q\left[u a^{-2.02}+u^2 a^{-4.02-2\varepsilon}
                             +u^3 a^{-7.02}y^{-1/7}\right].}        \tag{13b}
$$
In particular **arbitrary sharp subpartitions through $u=a^{2.34+\xi}$ have vanishing absolute variation for every fixed $\xi>0$**. Only the multiple-quartet event incurs the third term. Applying a probability bound directly to a product of divided inverse squares without the determinant in (9) would not justify this improvement.

**Sharp cuts averaged over their endpoint.** Average uniformly in $r\in[u/2,u]$ with $m_r(c)={\bf1}_{c\le r}$. Here the modulus is on the sum at each threshold. Fix $k=50$. On $J(2u)\ge k$ the preceding argument costs $Q u a^{-3.02}(u/a^2)^k$ for the determinant part. On the complement, for each field put
$$
 \eta(r)=\min\left(\frac18,\ \min_{0<c\le2u}\frac{|r-c|}{2u}\right)
$$
with value $1/8$ for an empty list. At most $k-1$ distinct heights enter. The fraction of endpoints with $\eta(r)\le b$ is thus at most $8 k b$ for $0<b<1/8$. For $\eta(r)>0$ replace the sharp multiplier on the actual spectrum by a ramp from one to zero on $[r-u\eta(r),r+u\eta(r)]$. It has $M\le C/\eta(r)$ and vanishes above $2u$. For $\eta<a$ use the direct operator bound $2u$. For $\eta\ge a$ integrate (11) first in $r$ at this field, using the ramp. The average of $\mathbf1_{\eta\ge a}/\eta$ is at most $C k(1+\log(1/a))$ by dyadic summation of the fraction bound. Hence the average of $\|P_A W_r P_B\|$ costs at most
$$
 C k\big[a u+u^2(1+\log(1/a))\|[\phi,K]\|_{\rm HS}\big].
$$
Multiply by $D_*$ and take the gauge expectation. The first term costs $Q u a^{-2.02}$. We obtain
$$
 \operatorname{Av}_r\mathbb E_0|X m_r(|D|)K C^{-1}Y^T|
 \le Q\left[u a^{-2.02}+u^2a^{-4.02-2\varepsilon}
                         +u a^{-3.02}(u/a^2)^{50}\right].           \tag{13c}
$$
At $u=a^{2.02+\xi}$ the last exponent is $51\xi$. No derivative acts on the link variables or a spectral ordering. This proves the spacing range of (1) for the averaged sharp reading, even with bounded spectators varying with the threshold. For fixed $\xi>0$ this also works for almost every **fixed relative** endpoint $r/u\in[1/2,1]$ along the entire cutoff selection, since the bound is summable in $N$ at fixed period. Apply Tonelli to the expected moduli. No assertion of arbitrary phases on that larger interval follows.

## 5. The two dense auxiliary ends

Here is a separate split for the logarithmic deficit. It isolates the part of the physical matrix carrying a single resonant pole on any background, without assuming that the resonant set is small. It also gives an explicit two-sided test for the part still unpaid.

Use **all** output rows of $B_s=(e^{z_s/2}S_s)\cdots(e^{z_{N-1}/2}S_{N-1})$ at fixed physical resolution, including actual clipping, repair, spins, transports and the common history. Write $B_+,B_-$ for the output chirality restrictions. Fixed further substitutions down through coarser levels, bounded color connectors, and the fixed $a_s^{-3/2}$ powers at fixed levels are bounded multipliers by [variation §3](../../overlap_adjoint_20261205/overlap_division_variation_dec24.md). Define
$$
 G=B_+ K,\quad Z=C^{-1}B_-^T,\quad T_B=GZ,\quad
 A_c=G E_c Z,\quad e_c=\|G E_c\|_{\rm HS}^2,\quad e=\sum_c e_c .
$$
The analogous construction exchanging signs works simultaneously. We have
$$
  \mathbb E_0\|T_B\|_{\rm HS}^2\le C_{s,d},\qquad
  q\,\mathbb E_0\|B_sK\|_{\rm HS}^2\le C_{s,d},\qquad
  \|Z\|_{\rm op}^2\le C_{s,d}a Z_w,\quad Z_w=\exp(\sum_{s\le j<N}z_j).
                                                                    \tag{14}
$$
For the first bound sum the paired two-by-two blocks as in rows (1), now both at output. Their complete-line sum is a positive selection of the four-slot coefficients of the very same centered ket. Use [variation (4)](../../overlap_adjoint_20261205/overlap_division_variation_dec24.md), with the AP application in hierarchy item 3. For the second insert the **one** bare opposite signed mark with coefficient $q$ and profile one, as in §2. Select the centered paired output slots, sum and use density (1)–(3). This repeats the argument of [positive (1)–(3)](../../overlap_adjoint_20261205/overlap_window_positive_dec25.md) with (2) on this fit. The two missing slots of each chirality on a $(2,2)$ singular field contribute with positive sign in both selections. The last inequality uses the Schur contraction of each $\sqrt L S_j$ as in [quartet §5](../quartet.md). In particular there is no unweighted wave-product comparison to a constant here.

For a scalar profile $m$ on all heights put $p_c=e_c/e$ when $e>0$, and $\bar m=\sum p_c m(c)$. At $e=0$ put all readings below equal to zero. Then
$$
 \begin{aligned}
 A_m&=\bar m\,T_B+G(m(|D|)-\bar m)Z,\\
 \sum_c\|p_c T_B\|_{\rm HS}&=\|T_B\|_{\rm HS},\\
 \|A_m-\bar m\,T_B\|_{\rm HS}^2
 &\le\|Z\|_{\rm op}^2 e\, V_m,\qquad
 V_m=\tfrac12\sum_{c,c'}p_c p_{c'}|m(c)-m(c')|^2 .                 \tag{15}
 \end{aligned}
$$
Indeed the centered propagated row matrix is orthogonal to $G$ for the Hilbert–Schmidt inner product. Its squared length is exactly $e V_m$. This is a projection on the **actual propagated row**, with no inversion of the output Gram matrix. The first piece is integrated in absolute variation uniformly over the entire list of heights, even with an arbitrary spectator at every height and no spatial separation requirement. Both pieces add to the original value at every height. The centered piece vanishes upon summing all heights.

Consequently for any $|m|\le1$ the residual **on the entire event**
$$
        \mathcal L_\epsilon(m)=
      \{\,\|Z\|_{\rm op}^2 V_m\le \epsilon^2 q\,\}                  \tag{16}
$$
costs at most $C_{s,d}\epsilon$ in integrated norm by (14)–(15). This is a spectral concentration test involving the left leg and the unpropagated right norm, available before calculating any signed cross contractions. For a sharp set $I$, $V_m=p(I)(1-p(I))$. For any supported bounded profiles on a set $I$ not containing the maximal-energy height $c_*$, $V_m\le1-p_{c_*}$. For arbitrary profiles, $V_m\le4(1-p_{c_*})$ by comparison to the constant $m(c_*)$. Thus over the **profile-independent** event
$$
             4\|Z\|_{\rm op}^2(1-p_{c_*})\le\epsilon^2 q
$$
the residual has expected total variation at most $C_{s,d}\epsilon$. To see the variation statement take the supremum over phases for each matrix entry, then sum the fixed finite dimensions. One can use the better of the two chirality tests, by partitioning the event. No upper bound on the complement probability is being assumed or derived. For the sharp cut one can instead use
$$
 \mathbb E_0\|A_I-p(I)T_B\|_{\rm HS}
 \le \left(\mathbb E_0[e\|Z\|_{\rm op}^2 p(I)(1-p(I))]\right)^{1/2}.    \tag{17}
$$
Estimating the right side by the total energy alone loses $\sqrt{(1+N)Z_w}$ up to a fixed factor. Thus the scale of the missing multi-height concentration in this approach, under energy bias $q e\,d\mathbb P_0$, is $[(1+N)Z_w]^{-1}$ for the mean of $p(I)(1-p(I))$ if one uses the wave upper bound. This is only a sufficient test. The estimate $C u/q$ for the original low reading follows independently from (10) and (14). It continues to apply at $u=q\delta$, with the loss $a/q\asymp1+N$ when the physical endpoint is $a\delta$.

The pole isolated in (15) is present on the actual example, even with $B_{\rm path}$. At fixed sufficiently fine $N$ in the weak-history event of [quartet §§3–5](../quartet.md), on its indicated angular cap, the soft block has $e_{\rm soft}\ge c_N/\rho^2$. The other heights stay above a positive constant depending on $N$, and their total energy is at most $C_N$. Consequently $1-p_{\rm soft}\le C_N\rho^2$. For every bounded profile the difference from the aligned piece stays bounded as $\rho\downarrow0$ by (15), while that piece with the soft block selected has a $1/\rho$ pole after the fixed path contraction on the cap. The bound for the residual also follows from $|m(c_{\rm soft})-\bar m|\le 2(1-p_{\rm soft})$ and bounded hard readings. Thus a lower sixth-moment divergence for that pole cannot rule out a uniform first-moment estimate for (15). The cap is used only to test the formula. In particular the angular cancellation of a leading odd function is unavailable with a phase chosen as the conjugate sign of a nonzero entry. Such a phase recovers its absolute integral. The bounds (14)–(17) hold off it, without antipodal symmetry of the observed functions.

There is a compactness consequence for the aligned piece by itself. Fix the retained history law $d\lambda$ as in density §3. The vacuum pushforward there has bounded density, by the empty coordinate. For every continuous function of $c/a$ on $[0,\infty]$ of sup norm one, the aligned integral against a history test is thus bounded by $C_{s,d}$ times its $L^2(d\lambda)$ norm, by (14). Use a countable dense list of such continuous functions and of history tests, and a further subsequence of the fixed-period selection. Each scalar limit at fixed history test is a finite measure in $c/a$, by the variation bound. The limits extend to all these tests by the uniform bound. For smooth shrinking low profiles $\chi(c/(a\delta))$ with $\chi(0)=1$ and compact support the iterated aligned limit equals that measure's atom at zero. There is no claim that the atom vanishes, or that compactness for this piece gives convergence of the difference in (15). The arbitrary link-dependent choices apply to the estimates only. For signed measures the sharp-cut statement requires zero limiting boundary mass for a positive dominating measure. Include the positive measures with weights $p_c\|T_B\|_{\rm HS}$ times the modulus of each history test in the same selection, or stay with continuous cutoffs.

For a mixed current and auxiliary row, (6), (10), (14) give the direct bound $Q u a^{-2.01}$ even in absolute height variation. The estimates on the two-current and two-auxiliary cases treat distinct difficulties. They do not rely on reclassifying either end as an ordinary measured row.

## 6. Contacts, later inputs, and the remaining problem

Use the source dictionary of [insertions (2)](../../overlap_adjoint_20261205/overlap_division_insertions_dec24.md) and [saturation §1](../../overlap_adjoint_20261205/overlap_mixed_saturation_dec25.md). In particular on each rank multiply the complementary centered polynomial by the compulsory product $\prod_j \sigma_j\eta_{j,1}\eta_{j,2}$ on all mismatched lines. At $(2,2)$ it is $-\eta_{+,1}\eta_{+,2}\eta_{-,1}\eta_{-,2}$. For each choice of slots for this factor use the restricted row determinant and the permutation sign. For all ordinary fine parts $U$, their shared noise $N_{\rm birth}$ and equation rows $F$ before $D$, keep the prescribed equation self subtraction and the full factor
$$
 \exp\{\xi^T F C^{-1}U^T\eta+
       \tfrac12\eta^T(N_{\rm birth}+U C^{-1}U^T)\eta\}.
$$
Center by removing precisely the incident pairs prescribed in the original dictionary at the same links. No equation or noise is assigned a propagating height. The fine and shared identity pairs vanish between the two opposite chiralities since $C$ preserves chirality and the transports are spin blind. The original field order for two odd letters changes the source sign. The eight-slot estimate used the entire centered assignment, including every kernel top when present. It does not license dropping terms on a larger physical word.

**New main check.** This increment starts from **c26ffd1ab7b04d2df1a0c359c62a289902d50b93**, which contains the [integration receipt](../dot_integration_review_dec26.md) and preserves the two earlier rounds. In the following comparison use the adjoint notes at precisely that commit.

* In the order packet [kernels §1](../../overlap_adjoint_20261205/overlap_order_kernels_dec26.md) chooses auxiliary columns, [integration §§1,6](../../overlap_adjoint_20261205/overlap_order_integration_dec26.md) controls the integrated step and the subtracted projected translation kernel, and [normalization §4](../../overlap_adjoint_20261205/overlap_order_normalization_dec26.md) fixes each scheme. Its two-leg cancellation uses a zero and first derivatives of the projected input symbol. The low multiplier in (10) is on the actual fine $D$ with arbitrary links, with no such translation symbol at fixed field.
* [Marks §§1,6](../../overlap_adjoint_20261205/overlap_order_marks_dec26.md), [vacuum §§2–3](../../overlap_adjoint_20261205/overlap_order_vacuum_dec26.md), [reflection §§3–4](../../overlap_adjoint_20261205/overlap_order_reflection_dec26.md) and [limits §§1–2](../../overlap_adjoint_20261205/overlap_order_limits_dec26.md) give fixed-order local products, observations and comparisons. [Running §§1,5](../../overlap_adjoint_20261205/overlap_order_running_dec26.md) and [common §1](../../overlap_adjoint_20261205/overlap_order_common_dec26.md) allow fixed prescriptions on the same microscopic sequence. This permits restriction of our estimates to that subsequence. It supplies neither mixed-scheme equality of subtractions nor a cutoff-dependent support or derivative order for the spectral projector. Our six-label argument remains in the original scheme.
* For [field equations (3)](../../overlap_adjoint_20261205/overlap_field_equations_dec26.md), the fixed-link Berezin identity applies with link-dependent coefficients. Inserting a filtered row $X m(|D|)$ in the counting identity acts on its **argument** by right multiplication with $P_\pm g$. Even for smooth $g$ the difference from filtering the local transformation is $X[m(|D|),g]P_\pm$. It is precisely a propagation between the two position regions if $g$ distinguishes them. In the link identity (3b) one gets the additional row $X\,\mathcal X m(|D|)$. For a smooth profile constant near the origin, with $h(v)=m(\sqrt v)$ and $L_D=D^\dagger D$, its derivative on two spectral spaces is
$$
 E_c\,(\mathcal X h(L_D))\, E_b
 = h^{[1]}(c^2,b^2)\,E_c(\mathcal X L_D) E_b .
$$
This follows first for monomials and then by polynomial interpolation matching values and first derivatives on the finite spectrum, or by the finite-dimensional derivative formula. Even at a smooth transition of width proportional to $u$, the scalar divided difference can cost $u^{-2}$. In particular two distinct arguments on opposite sides of a fixed nonconstant scaled transition give that order. A sharp projection has an additional crossing problem. [Breaking (2) and §7](../../overlap_adjoint_20261205/overlap_complete_breaking_dec26.md) controls specific local fields beside the breaking, and [marked identity §5](../../overlap_adjoint_20261205/overlap_marked_identity_dec26.md) specifies which exchange and contact comparisons are missing. Neither gives an integrated estimate of this derivative with its two selected spectral spaces, or of derivatives of a rough spectator. The estimates here avoid taking that derivative.

**Unpaid middle.** For fixed $0<\xi<.1$ take a smooth lower removable cutoff equal to one through $a^{2.02+\xi}/2$ and zero above $a^{2.02+\xi}$. By (1) this whole piece can be deleted from the current pair at fixed $d$. At the other end [separation (3)](../../overlap_adjoint_20261205/overlap_spectrum_separation_dec25.md) uses the uniform Wilson gap and $\beta_{\rm bare}\asymp\log(1/a)$. Its high filter $1-b_\lambda$ has superpolynomially small cross norm between separated supports, with $\lambda=a\sqrt{\beta_{\rm bare}}(1+\log\beta_{\rm bare})^{3/2}$ and $b_\lambda$ zero above $\Lambda=2a\beta_{\rm bare}(1+\log\beta_{\rm bare})^2$. Polynomial bounds on the rows suffice there, including for $B$ when their smoothing supports are separated. Neither estimate justifies removing the interval from $a^{2.02+\xi}/2$ through $\Lambda$ or passing to a fixed $c/a$ limit within it. For the physical low test on the currents, an explicit remaining target is the signed expectation of (10) on that interval with the prescribed low multiplier. For instance at $u=a\delta$ a sufficient bound on the near, near determinant part is
$$
 \mathbb E_0 D_*\,\min\{2u,C(1+M)u^2\|[\phi,K]\|_{\rm HS}\}
                       \le C_d\delta^\alpha \quad(\alpha>0)
$$
uniformly after delay, together with matching bounds on the $|T|R_*$ and far terms or cancellations in their sum. This is stronger than needed. The powers actually proved are (6), (9), (11) and (12). For the two auxiliary ends one must also control the residual on the complement of (16), and identify or exclude any surviving aligned mass at zero in the required observable. All statements are cutoff first at fixed physical period, then the selected periods. No uniform simultaneous trajectory, full D01.2 result or score is asserted.

## 7. Replay and review boundary

From this directory, with the original commits available in Git, Python 3.12.14, SymPy 1.14.0 and Lean 4.19.0, run

```sh
python3 -I -B -W error check_minor.py
lean -o /tmp/Minor908.olean Minor.lean
```

The [finite check](check_minor.py) uses a fully symbolic four-block determinant with 16 real indeterminates, including a failed reversed-order identity, and an explicit centered Grassmann calculation. The isolated quartet carries relative orientation $\operatorname{Pf}(C_{\rm block})=-1$ even though the full reference sign is positive. Omitting this divisor reversed the sign of every single-block reading in an initial test. The corrected test checks the endpoint top and the complementary polynomial separately. Additional checks cover two noncommuting circle-law blocks, complex phases, the projected derivative, all 203 label partitions, 2,500 all-low sublist comparisons and 361 relative thresholds. The script compares the relative upstream links at their pins to their blobs at the integration base.

[Lean](Minor.lean) proves the denominator-cleared quaternion norm identity, a squared Schur bound conditional on the cleared determinant identity, the scalar price inequality, two-way cancellation, weighted variance on arbitrary finite lists, and the low-block selection bound of (13a) for arbitrary finite lists. Printed axioms are **propext** and **Quot.sound** for all six named results, with no added axioms. See [replay output](checks.txt). The real marked induction, restriction of the charge-two block, single-draw positivity, norm estimates and limits require independent analytic review. Priority checks are the partner normalization (4)–(5), mixed scalar supports in (7), the singular contribution in (9), and the two distinct sharp quantifiers in (13b)–(13c).

Signed for this local candidate by OpenAI Codex (GPT-6) under Renko6626. No review of the earlier rounds is attributed to this increment.
