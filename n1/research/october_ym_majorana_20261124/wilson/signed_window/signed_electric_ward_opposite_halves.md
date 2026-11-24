# All coherent components on the marked electric slab

In the original oriented Wilson–Majorana thermal measure let $g^2=K/\log N$, $K>0$, and $m_N\to0$ through real values. In an elementary electric clover corner divide the curvature by $g$ and put the gluino at either endpoint of the same temporal slab, with its original parallel transport when split. Pair this insertion with a magnetic clover–gluino divided by $g$ at a different slice. For every coherent component, including the two opposite to the [kernel-facing rows](signed_electric_ward_full_strip.md), the signed trace for spatial profiles $f,h$ has the estimate
$$
 |\partial_t^r C_{f,h}(t)|\le C_K\|f\|_2\|h\|_2
                 \frac{r!}{\min(t,N-t)^r}.
 \tag{1}
$$
For an opposite component place the current at its gluino endpoint in the time-gap convention. Placing every component at a common slab center instead shifts the corresponding bounds by at most half a step. The norms use counting on fine spatial sites. For $f=h=N^{-3/2}$ the original sum over the sink against the spectator at the origin is precisely the normalized double sum; at a compact interior time fraction its $r$th backward difference is $O_{K,r}(N^{-r})$. This covers the complete unsplit electric clover–gluino and all spin components for the forward-facing corners at the lower clover of the point-split current and the backward-facing corners at the upper clover.

**Ordered insertion.** In temporal gauge write $W=vF=CC^*$, where $v$ is the spatial Wilson weight, $F$ the exact canonical Fock density, and
$$
 C=v^{1/2}e^Q(\det B)^{1/2}\Gamma(B^{-1/2}),\quad
 Q=-c^TA_{\rm can}c/2,\quad B=B_m.
$$
These are [the canonical transfer factors](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md). With gauge convolution $K_\beta$, set $X=C^*K_\beta^{1/2}$, $T=XX^*$ and $L=X^*X$. On the spatial Haar–Fock Hilbert space let $P$ be the projector onto gauge invariants. All three maps intertwine the gauge action. Their positive transfers have the same physical thermal trace $Z$. The generator $J_i=-iX_i$ differentiates the marked spatial bond in a fixed endpoint color. Its convolution insertion for $\sqrt\beta v^i$ is $-2i K_\beta J_i/\sqrt\beta$ up to the prescribed orientation sign.

In increasing slice order the upper opposite coherent variable gives $W_l K_\beta J_i W_u c_i^*$. Factor $W_u=CC^*$, insert the cut after $C_u$, and keep the displayed order. Relative to the upper slice the exact operator following the last $T$ is
$$
 -\frac{2i}{\sqrt\beta}(C^{-1}J_i C) M_i,
 \qquad M_i=C^*c_i^* C^{-*}.
 \tag{2}
$$
Indeed $C^*K_\beta C(C^{-1}J_i C)M_i C^*=
 C^*K_\beta J_i W c_i^*$. The lower opposite row follows by taking the adjoint of the local word, with its original Clifford multiplier and orientation. Restoring the temporal holonomy identifies the two endpoint colors by exactly the original parallel transport. Summing color before restriction to $P$ makes (2) physical.

**Uniform locality.** For all sufficiently large $N$, $B=(4+m)I-H$, $\|H\|\le3$, and $3/(4+m)\le q<1$. The convergent binomial series for $B^{1/2}$ and $B^{-1/2}$ has operator-norm error $C e^{-cr}$ after degree $r$. A single bond differentiation replaces one factor by a fixed-rank operator of uniformly bounded trace norm. Two differentiations cost at most a quadratic polynomial in the degree. Thus differentiated tails satisfy the same exponential bound in trace norm (with a smaller $c$); their truncations are supported within the degree-radius neighborhood of the differentiated bond. Matrix elements of the undifferentiated powers have exponentially decaying tails as well. These statements are uniform on every original configuration and all spatial tori, with periodic distance. For $D=(\det B)^{1/2}\Gamma(B^{-1/2})$, its left and right logarithmic Fock derivatives are scalar traces and $d\Gamma$ of trace-class one-particle coefficients. The inequalities $|\operatorname{tr}H_1|,\|d\Gamma(H_1)\|\le\|H_1\|_1$ follow by singular-value decomposition into rank-one matrices. The same estimate applies to pair operators with trace-class coefficient. Conjugation by $D$ acts on the canonical rows by $B^{\pm1/2}$; conjugation by $e^{\pm Q}$ acts by a finite-range shear because its second commutator with a linear row vanishes. Differentiating a shear or a canonical product preserves the preceding support and tail bounds. Consequently the Fock parts of the two logarithmic derivatives of $C$ are uniformly bounded even operators, exponentially approximable about the marked bond. The same estimates hold for a second derivative, now allowing products of two such operators. The rows $M_i$ and their adjoints are uniformly bounded linear canonical rows exponentially approximable about their site; their entire coefficient matrix has bounded operator norm by the explicit one-particle conjugations.

**Slice electric moment.** For a fixed bond use its three endpoint generators $J_a$ and $J^2=\sum_aJ_a^2$. Write $\langle A\rangle_T=Z^{-1}\operatorname{Tr}(P T^N A)$ and likewise for $L$. The [electric Casimir estimate](signed_electric_casimir_tail.md) gives $\langle J^2\rangle_L\le C\beta$. For the physical slice state one has
$$
                  \langle J^2\rangle_T\le C\beta .                 \tag{3}
$$
Indeed the positive slice marginal has mean defect $O(1/\beta)$ per original spatial plaquette by the [spatial curvature estimate](signed_spatial_curvature_law.md). For its SU(2) plaquette coordinate $q$, the squared color-vector norm $1-q^2\le2(1-q)$. Therefore
$$
 \left\langle\sum_a |X_a\log v|^2\right\rangle_T\le C\beta,
 \qquad |X_a^2\log v|\le C\beta .
$$
The first inequality uses that a bond belongs to a fixed number of spatial plaquettes; the second is pointwise. Now
$$
 Z\langle J^2\rangle_T=\sum_a\|J_a X L^{(N-1)/2}P\|_{\rm HS}^2.
$$
Commute $J_aX=XJ_a+[J_a,C^*]C^{-*}X$. By locality and the spatial marginal the second term contributes at most $C\beta Z$ to the sum of squared norms. The first term squared is the trace of $\sum_a J_aLJ_a$ against $P L^{N-1}/Z$ after normalization. Since
$$
 2\sum_a J_aLJ_a=J^2 L+LJ^2-\sum_a[J_a,[J_a,L]],
$$
the first two traces give $2\langle J^2\rangle_L$. The double commutator passes through the convolution onto $W$. Its normalized trace equals that of $C^{-1}[J_a,[J_a,W]]C^{-*}$ in the positive slice state, since $K_\beta^{1/2} L^{N-1}P K_\beta^{1/2}=C^{-*}T^N P C^{-1}$. Its norm pointwise is at most $C(1+\beta+|X_a\log v|^2)$ by differentiating $W=CC^*$ twice with the locality bounds above. This proves (3). No projector is inserted between colored factors. At finite volume the convolutions $K_\beta^{1/2}$ are smoothing by the factorial character tail, and $C,C^{-1}$ are smooth bounded multipliers there. All differentiations and cyclic traces with two generators follow by differentiating those smoothing kernels or approximating by spectral cutoffs. The constants in (3) are independent of this finite-volume regularity argument.

**Spatial row with a differential.** Fix one clover orientation. The label $i$ ranges over sites $x_i$ and the three colors, and distinct sites mark distinct bonds. All finite spin and orientation multiplicities are treated by a finite sum. Put $f_i=f(x_i)$. The leading part of the sum in (2) is $S=\sum_i f_iM_iJ_i$. It satisfies the following form estimate, and so does its adjoint:
$$
 \|S\xi\|^2\le C\left(\sum_i |f_i|^2\|J_i\xi\|^2+
                                   \|f\|_2^2\|\xi\|^2\right).       \tag{4}
$$
Split into real and imaginary profiles and into Hermitian linear canonical rows and their imaginary multiples. For each resulting real Hermitian case the anticommutator $a_{ij}=\{M_i,M_j\}/2$ is a real scalar Gram matrix of bounded operator norm. Moreover $\|[J_i,M_j]\|+|[J_i,a_{ij}]|\le C e^{-c d(x_i,x_j)}$. For the second term, the differentiated row at $i$ overlaps $M_j$ by at most this tail; the remaining product uses the first term. These bounds follow by the local polynomial approximation above, differentiating the coefficient of a row at $j$ with respect to bond $i$. The rows $[J_i,M_i]$ are exponentially localized about $i$, so their smeared sum has norm at most $C\|f\|_2$ by the canonical anticommutator and the bounded row and column sums of the exponential kernel. Thus $\|S^*-S\|\le C\|f\|_2$.

Expanding $S^2$, its terms with two generators equal
$$
 \sum_{i,j} f_i f_j a_{ij}J_i J_j+
               \tfrac12\sum_{i,j}f_i f_j M_iM_j[J_i,J_j].
$$
The second term has only equal-bond pairs; their commutators are generators on the same bond and $f_i=f_j$ there. In the first term integrate $J_i$ by parts once. The Gram term is bounded in quadratic form by $C A^2$, where $A^2=\sum_i |f_i|^2\|J_i\xi\|^2$. The differentiated Gram, the equal-bond commutators and the remaining first-order terms $\sum_{ij} f_i f_j M_i[J_i,M_j]J_j$ cost at most $C\|f\|_2\|\xi\| A$: apply Cauchy–Schwarz to the convolution of $|f_i|$ with the exponential kernel against the sequence $|f_j|\|J_j\xi\|$. Finally $S^*S=S^2+(S^*-S)S$ and Young's inequality absorb half of $\|S\xi\|^2$, proving (4). The bound on $S^*-S$ gives the adjoint form. In the unreduced complex case the bounds add over the fixed four choices.

Commuting $J_i$ past $M_i$ in (2) leaves $[J_i,M_i]$, the odd product of the Fock logarithmic derivative with $M_i$, and the gauge term $-\tfrac i2(X_i\log v)M_i$. For the first two errors each summand has bounded norm and approximants in an algebra of odd canonical operators supported within distance $r$ of $i$, with error $C e^{-cr}$. Disjoint odd canonical operators anticommute, hence the smeared error and its adjoint have norm at most $C\|f\|_2$ by anti-commuting distant approximants and summing the exponential kernel. For the gauge term the uniform coefficient-row matrix bound gives pointwise norm squared at most $C\sum_i |f_i|^2 |X_i\log v|^2$ for the operator and its adjoint. Positivity, (3), (4), and the exact factor $2/\sqrt\beta$ therefore bound both thermal squared norms of the complete sum (2) by $C\|f\|_2^2$.

Apply the [two-sided thermal spectral Cauchy estimate](signed_electric_ward_full_strip.md) with the original magnetic spectator, whose two thermal squares cost $C\|h\|_2^2$ also in this slice representation (the change of polar factor is a gauge-covariant fiber unitary). It gives a bounded holomorphic function on $0<\operatorname{Re} t<N$. Cauchy's formula gives (1); integrating the derivatives over translated unit intervals gives the stated difference bound on the interior. Corners whose clover face is on the far side of an intervening slice and signed cancellations in the composite Ward mass require additional estimates.
