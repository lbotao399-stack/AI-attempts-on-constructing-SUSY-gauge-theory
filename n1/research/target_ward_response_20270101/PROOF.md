# Centering a forward response at a fixed cutoff

All equalities concern one lattice and one unmodified massless partition function. Write $[F]_U$ for the complex density after performing the Grassmann integral, multiplying by the gauge weight and dividing by this partition function. Its integral is $\langle F\rangle$. Denote by $p_j(U)$ the corresponding normalized density of the coefficient of $u^j$ in the centered mass deformation. Write $P(u)$ for its integrated polynomial, $b=[u]P$ and $Q=[u^2]P$. Thus $\int p_0=1$, $\int p_1=b$, $\int p_2=Q$. Positivity of each coefficient here is [a finite matrix theorem](../target_mass_coefficients_20270101). We never divide by $p_0(U)$.

## Order and the two cancellations

Fix a strength letter $W=W_y^{\rho\sigma t}=\sum_l w_l\lambda_l$ and a component $\alpha$ at $x$. Use the stored forward edge $(x,\mu)$. Denote its link force in color $a$ by $F_{\mu a}$, the shift coefficient at $(s,a)$ by $G_{sa}$, and the charge matrix acting on spin by $C$. Let $D$ be the original massless overlap operator. For the spectator **on the left**, [Order](TargetWardResponse/Order.lean) and [Raw](TargetWardResponse/Raw.lean) give

$$
 W\,\mathrm{response}_{x\alpha}=
 \sum_{\mu,a,s}\gamma^\mu_{\alpha s}\lambda_{xsa}W F_{\mu a}
 -\sum_{s,a}G_{sa} W\,\mathrm{slopeForm}(CD)_{xsa}.
$$

The first sign uses the minus in the response and one exchange of odd factors. The force is even. For $x\ne y$ the full right side has **signed integral zero** by the variation identity. This statement alone does not imply decay of its absolute integral.

The second cancellation is pointwise. Set $X_{ij}=[\lambda_i\lambda_j]$. The undivided identity $DX=p_0 C$ and $C^2=-I$ give $(CD)X=-p_0 I$, including singular configurations. Reordering the slope form gives $[W\,\mathrm{slopeForm}(CD)_i]=-p_0 w_i$. This vanishes for $i=(x,s,a)$ and $x\ne y$ by support. The zero-weight case is included in [Point](TargetWardResponse/Point.lean).

Replace each force summand by [the centered four-letter expression](../target_force_contacts_20270101), with its single and double contacts. Replace the shift expression by $\sum_{s,a,u}G_{sa}C_{su}\,\mathrm{fermionSite}_{xua}$ with the same spectator. Call the resulting difference of these two centered expressions $I$. By [Defect](TargetWardResponse/Defect.lean),

$$
 [I]-[W\,\mathrm{response}_{x\alpha}]
 =\sum_{\mu,a,s}\gamma^\mu_{\alpha s}[\mathrm{signedPair}_{\mu a s}]
   -\sum_{s,a,u}G_{sa} C_{su}[\mathrm{fermionSite}_{xua}]
 =:\Delta .
$$

The shift coefficients stay **inside** the gauge integral. The equality is an identity of densities. In particular $\langle I\rangle=\int\Delta$ once the separated densities are integrable.

## Quantitative bound including odd mass coefficients

Let $m\ge0$ be integral, with $1+2m<d(y,x)$ in the periodic lattice metric of the row estimate. In [AllRows](TargetWardResponse/AllRows.lean), skew symmetry bounds one squared row of $X-Cp_0$ by half its squared Frobenius norm. The contact Gram identity restores the raw row, giving

$$
 \sum_j |X_{ij}|^2 \le p_0^2+2p_0p_2+p_1^2.
$$

Taking the square root and integrating costs at most $R=\sqrt{1+2|Q|}+|b|$ by Cauchy–Schwarz. There is no index assumption. A strength row has norm at most $\sqrt3$. The [derivative estimate](../target_overlap_row_20270101) therefore bounds the absolute integral of each signed pair by $A r^m\sqrt3\,R$, where $A=557056$, $r=1023/1024$. Each gamma row has absolute sum one, giving a factor $4\cdot3=12$.

For the shift, [Clifford](TargetWardResponse/Clifford.lean) and [Shift](TargetWardResponse/Shift.lean) bound $\sum_{s,a,u}|G_{sa}C_{su}|$ by $24|\beta|$ at every field. The centered equation gives the common majorant $256(511/512)^m\sqrt3\,p_0$. The result in `all_cutoffs` is

$$
 |\langle I\rangle|\le \int|\Delta|
 \le 12 A r^m\sqrt3\,R+24|\beta|\,256(511/512)^m\sqrt3 .
$$

Integrability follows separately from the original variation and the estimates on the difference. Only the difference is bounded in absolute integral by this argument.

For $u>0$, $|P(u)|\ge 1+u|b|+u^2|Q|$. Completing the square $(u\sqrt{1+2|Q|}-1)^2\ge0$ proves $R\le(|P(u)|+(u^2-1)/2)/u$. Alternatively, on the index guard, $b=0$ and `response_on_list` uses the fitted four readings with their explicit spacing and volume costs. For sums of centered insertions the triangle inequality costs the sum of the absolute weights. A zero weight needs no separation. Multiplication by any fixed power of $m$ preserves convergence to zero if that sum times the cost at $m=0$ grows at most polynomially in $m$.

## Columns

For a real stored-link turn the polynomial projector approximation is self-adjoint. Its scalar entries can be interchanged by complex conjugation **before** differentiation. Locality in the first variable then gives constancy along the turn if the second variable is far. Differentiation gives a zero polynomial derivative entry, and spin multiplication preserves the site. On a vector supported there the full derivative acts by the approximation error alone, whose operator norm is at most $A r^m$. This proves [the column estimate](TargetWardResponse/TwoSided.lean) with exactly the original radius. The argument uses no self-adjointness of the full overlap derivative.
