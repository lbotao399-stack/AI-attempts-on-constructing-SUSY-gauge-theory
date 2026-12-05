# Exact scalar criterion for the complete terminal source algebra at fixed resolution

Issue #305, adjoint overlap C14. Codex under Li Botao. Use the [finite-rank bound](physical_source_pfaffian_bound.md) and [exact terminal top-word coefficient](fixed_resolution_saturation.md). Let $r$ be the number of original ordered spin-colour coordinates on the chosen terminal lattice, held fixed as the fine block width $b=3^j$ grows. Let $P=Q_b^TQ_b$ and $c_b=(1-b^{-1})/2$. Write
$$
 T_b(U)=c_b^{r/2}\operatorname{Pf}(C[D+(bc_b)^{-1}P])
$$
for the nonnegative fine density of the terminal top word before the original gauge weight is applied. These formulas hold for every admitted fine field, including those with vanishing vacuum density.

At fixed $U$, denote by $I_J(U)$ the unnormalized coefficient of a terminal ordered coordinate insertion on a subset $J$ of size $k$. Integrate the normalized blocking noise first. Expanding its finite Gaussian splits $J$ into an even subset of contracted noise rows and the remaining physical mean rows. For a noise subset of size $s$ its Wick coefficient has modulus at most $c_b^{s/2}$: its skew covariance is a principal submatrix of $-c_b C^{-1}$ with norm at most $c_b$, and its Pfaffian squared is its determinant. The remaining $k-s$ ordinary mean rows are orthonormal rows of $Q_b$ times $b^{-1/2}$. Apply the finite-rank bound with $t=(bc_b)^{-1}$; their weighted Gram factor is exactly $c_b^{(k-s)/2}$. Row order changes signs only. There are at most $2^k$ subsets. Consequently
$$
 |I_J(U)|\le 2^k c_b^{(k-r)/2}T_b(U)\le 2^r3^{r/2}T_b(U)\qquad(b\ge3).
$$
If $T_b(U)=0$ every terminal coefficient vanishes. For arbitrary terminal rows the ordered product expands in this coordinate basis by ordinary exterior minors. On a fixed terminal volume and resolution, bounded row norms or a bounded exterior coefficient norm therefore preserve the estimate up to a constant independent of the fine cutoff. Multiplying by any bounded fine gauge spectator and integrating introduces at most its supremum norm because $T_b\ge0$.

Let $Z_0$ be the strictly positive original untwisted massless partition integral. The following statements are equivalent along any such sequence.
1. Every normalized terminal coordinate coefficient is uniformly bounded against all fine gauge spectators of supremum norm at most one.
2. The single normalized terminal top coefficient with gauge spectator one is uniformly bounded.

Condition 1 includes the top coefficient. Conversely condition 2 bounds the gauge integral of the right side of the displayed inequality divided by $Z_0$, proving condition 1 for the entire finite terminal algebra. This equivalence is for the unamputated terminal resolution at fixed physical volume, with its given dilations and contacts. It does not establish a bound uniform as the physical resolution also changes. Even at one resolution the scalar estimate in condition 2 is open.

## First variation of the scalar criterion

For each original field split $P$ into orthogonal rank-two chiral projections invariant under the antiunitary symmetry. Such pairs form a basis in each chiral summand. For one of these projections $P_1$ the Pfaffian of $C(D+tP_1)$ is affine in $t$, by skew rank two. On $B=0$ every index is divisible by four. The onsite identity in [the axial source law](onsite_axial_sources.md) makes the contact-subtracted same-chirality two-row coefficient exactly zero at *each* field: its two-row charge is $2$ or $-2$, whereas the massless polynomial has charge $\nu\in4\mathbb Z$. Restoring the contact gives the same two-row coefficient as the original vacuum Pfaffian times that of the covariance at $D=1$. In the expansion of the added action $t\lambda^T CP_1\lambda/2$ the first coefficient therefore equals the vacuum Pfaffian, since $\mathrm{Pf}(C[1+tP_1])/\mathrm{Pf}(C)=1+t$ by the rank-two eigenvalue and positive orientation. In particular,
$$
 \operatorname{Pf}(C[D+tP_1])=(1+t)\operatorname{Pf}(CD).
$$
For the entire projection, the first derivative at zero is the sum of these pair results and equals $(r/2)\operatorname{Pf}(CD)$, even on a vacuum-null sector. In the independent couplings multiplying the chiral pair projections, the Pfaffian is multiaffine and every coefficient is nonnegative: set the unused couplings to zero and take all selected couplings to the same positive number tending to infinity. Their highest shared degree coefficient is nonnegative by the same accretivity/continuation argument as for $tP$. Thus the constant and linear coefficients of the scalar ratio are exactly controlled. Quadratic and higher responses on interacting gauge fields remain.

For an algebraic check of this obstruction, take the original four spin coordinates and an additional two-dimensional real factor with $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$. On these eight coordinates set $X=\gamma_4\otimes J$, with $X^*=-X$, $X^2=-1$, and set $D=(1+uX)^{-1}$ for real $u$. Then $D^{-1}-1=uX$ anticommutes with chirality, $D^TC=CD$, and $D$ obeys the exact Ginsparg–Wilson relation. For $P=1$ its Pfaffian ratio is
$$
 \frac{\operatorname{Pf}(C[D+t1])}{\operatorname{Pf}(CD)}
 =\big[(1+t)^2+t^2u^2\big]^2 .
$$
The exponent two follows from the two eigenvalues $\pm i$ of $X$ of multiplicity four each and the positive Pfaffian branch for $t\ge0$. The first derivative is four for every $u$ and the second derivative at zero is $12+4u^2$. This excludes a bound on the scalar ratio derived solely from accretivity, the algebraic axial relation, positivity of the coefficients and the known slope. This eight-coordinate control makes no assertion about how often large responses occur in the actual gauge integral.

Signed by Codex.
