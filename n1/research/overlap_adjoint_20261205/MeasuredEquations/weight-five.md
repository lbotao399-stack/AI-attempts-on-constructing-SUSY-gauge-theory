# The obstruction already occurs at weight five

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E10.2 and XuGap U1.U12.
Input [7cd726ab447f4ef39901bc5cffaf90ec8b1dca33](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7cd726ab447f4ef39901bc5cffaf90ec8b1dca33)
and the [first obstruction](plaquette.md) at 24da3287a3cc8a7b28f368fc406323b04173da61.
Li Botao, operator. OpenAI Codex GPT-6, author. 29 December 2026 UTC.

**Claim.** In the massless adjoint overlap setting of Plaquette §1, assume the common-schedule physical inputs of [FE](../overlap_schedule_field_equations_dec26.md) through weight five, including its dimension theorem, and the separated readings used there. At every sufficiently large selected period there is a sequence of **unit** vectors in the weight-through-five space $\mathcal N_{d,N}$ and a fixed smooth measured gauge average $G_N$ of width one such that, for every $0<\delta<1$,
$$
 \left|\omega_{d,N}\big(R^{V_N}(f)\,G_N\big)\right|
       \ \ge\ c_{d,\delta}\,
           \frac{M^{1-\delta}}{\beta^2 t_N^2}
       \ \longrightarrow\ \infty .                                \tag{1}
$$
Here $f$ is one fixed nonnegative smooth nonzero physical test. The labels can be chosen to converge on a subsequence in cutoff and then period to a unit vector with a nonzero weight-five component. The multiplier for the gauge equation is just one clover. The only additional literal terms are lower-weight gluino equations and summation by parts. They give **zero** against this measurement.

Thus a prescription leaving every gauge average untouched in the absence of unpaired elementary fermion sites cannot extend [All §3](../overlap_all_equations_dec29.md) through weight five. This is the next even weight. It is a statement about a proposed extension to arbitrary bounded converging sequences of null vectors. No claim of divergence is made for all normalizations of a given limiting label.

## 1. A clover independent of both varied links

Use the actual four-axis antiperiodic Majorana law, all components, periodic links, trivial imposed center, zero angle, positive exponent, smooth collar and one denominator, as in [Plaquette §1](plaquette.md). Use its pressure bounds (1), (2), (5), with $V=n^4$ sites and the time direction in that comparison chosen below. Use $e_a=-\mathrm i\sigma_a$ for vector coordinates and $T_a=e_a/2$ for the basis of the Lie derivatives.

Take **four different** axes $\mu,\nu,\lambda,\kappa$. Write $S,T,L,K$ for their respective forward covariant shifts on adjoint vectors. Let $(p_x,u_x)$ be the quaternion of the positive $\mu\nu$ plaquette in that order and $(r_x,w_x)$ the one for $\lambda\kappa$. For the actual clover at $x$ use its components in the $T_a$ basis, so by [Current (1)](../ward20_current_and_defect.md) and Plaquette (6),
$$
         P=F_{\lambda\kappa}
           =\tfrac12(1+L^{-1})(1+K^{-1})w,\qquad
         D=(1-T)P .                                                 \tag{2}
$$
Here $D$ denotes just this difference in this note. Neither $P$ nor $D$ depends on **any** $\mu$ link.

Fix a smooth radial $\rho$ with values in $[0,1]$, equal to one below $r_0>0$, zero above $r_1>r_0$, with $\sup s|\rho'(s)|\le\epsilon$. Take a slow transition in $\log s$ as in Plaquette §2. Put
$$
          b_x=\rho(|D_x|)D_x,\qquad A_x=\rho(|D_x|)^2D_x,\qquad
          H=\sum_x A_x\cdot u_x .                                  \tag{3}
$$
This time a cap on just $D_x$ suffices, since the derivative does not act on it. $H$ is the sum of a fixed finite smooth gauge-invariant stencil. Both factors are adjoint at $x$. In particular no untransported index is compared at distinct sites.

Take the sum of the two derivatives in [Current (2)](../ward20_current_and_defect.md), with no averaging. Contracting at every site with $P$ gives the velocity
$$
  \delta U_\mu(x)=\mathcal T(P_x)U_\mu(x)+U_\mu(x)\mathcal T(P_{x+\mu}),
      \qquad \mathcal T(v)=\sum_a v_a T_a .
$$
The outgoing left coefficient is $v=(1+S)P$. By the positive and negative link occurrences in the plaquette, its vector part has differential
$$
    \delta u_x = \tfrac12
       \{ p_x(v_x-(Tv)_x)+v_x\times u_x-u_x\times (Tv)_x \}.
$$
Consequently
$$
 \left|\langle P,\mathcal X_\mu H\rangle
               -\tfrac14\|(1+S)b\|^2\right|
        \le C(\epsilon+r_1)(\|u\|^2+\|w\|^2).                       \tag{4}
$$
All inner products sum over the sites. To prove (4), use $|A_x|\le r_1$, $|1-p_x|\le |u_x|^2$ on the collar and $\|v\|\le4\|w\|$. This replaces $\delta u$ in the pairing with $(1-T)(1+S)P/2$ at the stated cost. Commuting $T$ through $S$ costs at most $C r_1\|u\|\|P\|$, because the difference of these two transports is an adjoint plaquette rotation minus the identity, with norm at most $2|u_x|$. Thus the comparison is with $\langle A,(1+S)D\rangle/2$. Now $\langle A,D\rangle=\|b\|^2$. In $\langle A,SD\rangle$ change one factor of $\rho(|D_x|)$ to $\rho(|D_{x+\mu}|)$. For $s,t>0$ the cost per pair is at most $\epsilon s t|\log(s/t)|\le\epsilon(s^2+t^2)$, with zero cost if either vanishes. This gives $\langle b,Sb\rangle$. Orthogonality of $S$ proves (4).

## 2. A uniform lower bound in the original probability

For the unmarked probability $\mathbb P$ of Plaquette §1 there is a constant $c>0$ independent of the chosen cap such that
$$
                   {\bf E}\|(1+S)b\|^2\ge c V/\beta                 \tag{5}
$$
for sufficiently large $n$, with the onset allowed to depend on $r_0$.

In the reference probability $\mathbb Q$ of Plaquette (5) take direction $\kappa$ as the ordering axis for the layers. Condition on the $\kappa$ links and the transverse links on the initial slice. The off-seam plaquettes through $\kappa$ are the independent variables, with the appropriate orientation. Keep free only the $\lambda\kappa$ plaquettes at sites $x$ with all four coordinates even in $\{0,\ldots,n-1\}$ and with $x_\kappa\in\{2,4,\ldots,n-2\}$. For even $n\ge4$ their number is
$$
                     m=(V/16)(1-2/n)\ge V/32 .
$$
Condition on every other independent variable. The exclusion of $x_\kappa=0$ is essential. Its backward shift would read the seam plaquette at $n-1$, determined by the other plaquettes in that same column, including free ones. I missed this dependence in the original site choice. [Claude Opus 5.6 identified it and the corrected count](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1559#issuecomment-8182372063).

In the uncut vector
$$
       Z_x=((1+S)(1-T)P)_x
$$
the coefficient of $w_x$ is exactly $1/2$. Every other explicit $w$ argument in (2) has a nonempty displacement formed by choosing each of $\mu,\nu,-\lambda,-\kappa$ at most once. Such a site has at least one odd coordinate. Its $\kappa$ coordinate is either $x_\kappa$ or $x_\kappa-1$, both off the seam. The $S,T$ transports use $\mu,\nu$ links recovered from the other transverse families. The $K^{-1}$ transports use the conditioned ordering links. Every $L^{-1}$ transport uses a $\lambda$ link in an **odd** $\lambda$ column. This entire column is fixed by the conditioning, since recovery proceeds along $\kappa$ without changing the transverse coordinate. A wrap in any of the three transverse directions preserves the parity argument because $n$ is even. Thus the selected $Z_x$ are conditionally independent fixed translates of $w_x/2$. The group variables in the **actual** probability need no such independence.

On the identity sheet with $|w|\le1/2$ the conditional density in $w$ is at most $C\beta^{3/2}$. The complementary probability tends to zero. For every fixed $\tau>0$ the probability of $|Z_x|\le\tau/\sqrt\beta$ under this conditioning is at most $C\tau^3+o(1)$ uniformly in the translate. The union bound over subsets of size at least $m/2$ and $d\mathbb P/d\mathbb Q\le e^{C_0V}$ now give
$$
  \mathbb P\left\{\sum_{\text{selected }x}
         \min\big(|Z_x|^2,\tau^2/\beta\big)<m\tau^2/(2\beta)\right\}
         \le e^{C_0 V} 2^m(C\tau^3+o(1))^{m/2}\le e^{-V}
$$
for fixed sufficiently small $\tau$ and then large $n$. Indeed it suffices to choose $\log 2+\tfrac12\log(2C\tau^3)\le-32(C_0+1)$ and make the one-plaquette error at most $C\tau^3$. The expected count of selected sites with $|D_x|>r_0$ or $|D_{x+\mu}|>r_0$ is at most $C V/(\beta r_0^2)$ by Plaquette (2) and (2) here. Each costs only $\tau^2/\beta$ from the truncated sum. At the other sites $Z_x=((1+S)b)_x$. This proves (5).

By (4), (5) and Plaquette (2), first choose $r_1$ and $\epsilon$ sufficiently small, then $r_0>0$ and a single $\rho$ with these bounds. For all sufficiently large $N$,
$$
             V^{-1}{\bf E}\langle P,\mathcal X_\mu H\rangle
                   \ge c'/\beta .                                  \tag{6}
$$
The finite test [check_weight_five.py](check_weight_five.py) checks the two-link formula by differentiating the four factors directly, using integer quaternion numerators. It checks the displaced plaquettes against the independent columns and reconstructs the periodic links after changing one free plaquette, including a negative control at the seam. The large-volume probability estimate is analytic.


## 3. Eliminating the lower field coordinates

Here we use the dimension and separation results for physical fields. This step replaces the large list of high-weight directions of Plaquette §3. It uses the **same reference** $r$ for the even spaces of total weights through four and five. The single-label coordinates include all profile derivatives. By [Columns §§1, 3–4](../overlap_schedule_columns_dec26.md) the maps on the smaller space are the restrictions of the maps on the larger one. Use the mesh units of FE §3 for these coordinates. Put
$$
   \mathcal V_{\le5}=\mathcal V_{\le4}\oplus\mathcal V_{=5},\qquad
   \mathcal V_{\le4}=\mathcal N_{\le4}\oplus B ,
$$
where $\mathcal N_{\le4}$ is the limiting continuum null space at the reference $r$, and choose any fixed complement $B$. Equip the spaces with fixed norms.

**Bounded tests for the complement.** By FE Theorem 1 the common kernel of the linear forms
$$
    v\longmapsto
      \omega_\infty(O(v;f')W)-\omega_\infty(O(v;f'))\omega_\infty(W)
$$
on $\mathcal V_{\le4}$ is exactly $\mathcal N_{\le4}$, with separated physical test products $W$ and profiles $f'$ as in that theorem. Choose finitely many such forms separating $B$, by repeatedly lowering the dimension of their common kernel. Regard the same finite tests as a matrix $F_{d,N}$ of connected readings of the actual fields through weight five. Use [Limits §§1–4](../overlap_schedule_limits_dec26.md) with the scalar correction of FE §3 and the formal labels of FE after (15b). By convergence on a fixed basis, first in $N$ then in $d$, there are constants $c_0,C_0>0$ such that
$$
     |F_{d,N} v|\ge c_0 |v|\quad(v\in B),\qquad
     \|F_{d,N}\|_{\mathcal V_{\le5}}\le C_0                          \tag{7}
$$
for large selected $d$ and then all sufficiently late $N$ at that period. The finite test boxes and all their gaps are fixed before the period is increased.

For any $v\in\mathcal N_{d,N}$ at top weight five,
$$
                     |F_{d,N} v|\le C_d a^{1/20}|v| .              \tag{8}
$$
This is the separated estimate in the proof of FE (15). In detail, use FE (13)–(14b). For unit vectors the bare coefficients grow at most as $C_\epsilon M^{1+\epsilon}$. FE (6) on these fixed separated products pays this factor. The remaining one-label error and its mean correction cost $C_d a^{1/20}$. Extend by linearity. Consequently, whenever $v=v_{\rm low}+v_{5}$ lies in $\mathcal N_{d,N}$ with $v_{\rm low}\in B$ and $v_{5}\in\mathcal V_{=5}$, (7)–(8) imply
$$
                        |v|\le C |v_{5}| .                            \tag{9}
$$
Indeed $c_0|v_{\rm low}|\le C_d a^{1/20}|v|+C_0|v_{5}|$ and the first coefficient tends to zero for fixed $d$. The constant in (9) can be common on the same iterated tails. This is an estimate of the complement, not an assertion that the low-coordinate projection of a lattice null field is itself null.

**The block maps.** For the one-label propagation put
$$
   \mathcal L_{N,r}^{-1}=
   \begin{pmatrix}A&B'\\0&C'\end{pmatrix}
$$
in the first decomposition above. We need
$$
       \|A^{-1}\|\le C_\eta M^\eta,\qquad
       \|C'\|\le C_\eta M^{-1+\eta},\qquad
       \|A^{-1}B'\|=o(1)                                            \tag{10}
$$
for every $\eta>0$. The first is FE (7) at weight four. The second is Plaquette (12) at weight five. For the third write the one-step matrices as $(A_s,B_s',0,C_s')$ in the same block order, with the coarsest matrix on the left in $\mathcal L_{N,r}^{-1}$. In mesh units the single-step bounds are
$$
       \|A_s^{-1}\|\le K_0,\qquad
       \|B_s'\|+\|C_s'\|\le K_0/L_{s+1} .
$$
Indeed Columns (5)–(7) gives the upper bound on the full weight-five **input column**, including its low output, after multiplying by $L_{s+1}^4$. For the inverse on weights through four the reciprocal powers on the left are $L_{s+1}^{w+|\gamma|-4}\le1$. The remaining matrix has a bounded inverse on this fixed space by Columns (2), (5) and Step (1)–(3). Enlarge the constant for any finite initial steps. Block multiplication gives
$$
 A^{-1}B'=\sum_{s=r}^{N-1}
   A_{N-1}^{-1}\cdots A_s^{-1} B_s' C_{s+1}'\cdots C_{N-1}' .
$$
Each term is bounded by $\prod_{i=s+1}^N(K_1/L_i)$ for a fixed $K_1$. On the tail each ratio is at most $1/2$ and the last tends to zero. The finitely many earlier terms have the same vanishing tail. This proves (10).

**Choice of rows.** Take a basis of the free null space through four as in [Gluino §1](../overlap_gluino_equations_dec29.md), consisting of the 24 summation-by-parts directions and 16 gluino equations. Extend it to the free kernel through five, including the gauge equation
$$
                    F_{\lambda\kappa}^a\sum_\sigma
                                    \partial_\sigma F_{\sigma\mu}^a .
$$
It has a nonzero polynomial at weight five, as seen on the closed two-form
$dx_\lambda\wedge dx_\kappa+x_\nu dx_\nu\wedge dx_\mu$ in one color. Thus it is independent of the first forty. Use this one basis in FE (12), and denote the effective vectors of the first forty and of this gauge row by $w_{j,N}$ and $w_{*,N}$ respectively.

They are bounded, and the first forty projected to weights through four have smallest singular value bounded below on a tail. To see the latter, the reading matrix $\mathcal P\mathcal D_N$ has zero entries from a higher input weight into strictly lower total weight by Columns (5)–(6) and the raw lifts. Therefore the coordinates of each low row through four, before the correction of FE (9), are the same as in the restricted problem at cutoff $N$. Apply FE Lemma 3 there. The further corrections are $o(1)$ for this fixed list by FE (10). This proves the stated projection bound without identifying any high-weight lattice space with the lower lattice space.

Choose a unit coefficient vector $(z_*,z_1,\ldots,z_{40})$ in the kernel of the projection to $\mathcal N_{\le4}$ of
$$
 w=z_*w_{*,N}+\sum_j z_j w_{j,N},\qquad
 v=\mathcal L_{N,r}^{-1}w ,                                        \tag{11}
$$
where the projection is applied to **$v$** along $B\oplus\mathcal V_{=5}$. This is at most forty complex linear conditions on forty-one complex coefficients in the physical linear coordinates. Use the complex span of labels as in FE Lemma 3. The signed improper rotations acting antilinearly on that span impose no condition of being fixed by those rotations. Then $v\ne0$ by FE Lemma 3 and (10) of FE. By (9) and the second estimate of (10) here,
$$
                      |v|\le C_\eta M^{-1+\eta}.
$$
The low coordinates of $w$ obey $w_{\rm low}=A^{-1}v_{\rm low}-A^{-1}B'w_{5}$, so they tend to zero by (10) with $0<\eta<1/2$. If $|z_*|$ could tend to zero on a subsequence, the lower singular bound for the first forty would give $|(z_j)_j|\to0$, contradicting the unit choice. Therefore $|z_*|$ is bounded below. Multiplying by a phase if necessary, take $z_*>0$ and put
$$
                       V_N=v/|v| .
$$
Its coefficient on the displayed gauge equation is at least $c_\delta M^{1-\delta}$, before the common $a_r^4$. The only other terms in its literal are from the first forty. By (9) its weight-five component stays bounded below. Compactness in these finite-dimensional coordinates gives a subsequence with the claimed unit limits by FE (15). A common refinement over the selected countable periods suffices.

## 4. Divergence and exact repair

Choose $h\in C_c^\infty$ equal to one on a neighborhood of $\operatorname{supp}f$, with $0\le h\le1$. Set
$$
           G_N=A_0^{-1}a^4\sum_x h(ax)\, A_x\cdot u_x .              \tag{12}
$$
Take $A_0\ge1$ fixed large enough for the value and first six derivative bounds of [Widths (1)](../overlap_division_widths_dec25.md). The stencil and its derivatives are bounded on a fixed compact group product. It uses one microscopic gauge-average slot, including its indicated profile. No additional measured link is exposed. The same stencil works on all sufficiently large tori.

The first forty literal rows in (11) vanish in this reading by FE (2), (5) at fixed links, since $G_N$ has no letters. For the remaining one, FE (3)–(4) with $k=0,n_{\rm curv}=2$ gives exactly
$$
 \omega_{d,N}(R^{V_N}(f)\,G_N)
   =-\frac{a_r^4 z_*}{A_0 |v|}\,
       t_N^{-2}\frac{g^2}{2}
       \left(a^4\sum_x f(ax)\right)
       V^{-1}{\bf E}\langle P,\mathcal X_\mu H\rangle .             \tag{13}
$$
The derivatives are those of (3) in this note because the profile $h$ equals one on every incident stencil at a varied site on the tail. Translation invariance under gauge readings uses the signed site changes of [AP transfer §3](../overlap_antiperiodic_transfer_dec25.md). The sign, trace, collar and full fermion contribution belong to the original equation. With (6), $g^2=4/\beta$ and $a^4\sum f\to\int f>0$, (13) proves (1). The denominator $\beta^2 t_N^2$ grows more slowly than any power of $M$, by [Step §1](../overlap_schedule_step_dec26.md).

The even number $\mathsf n_N(V_N;f)$ stays bounded by the one-label estimates and so does the unmarked average of (12). There are no other physical positions, no unpaired elementary fermion sites, and no physical event. Thus neither the number nor [Several (6)](../overlap_several_equations_dec29.md) changes the divergence. In [equations (4), (6)](equations.md) the only measured hit is precisely $\gamma\dot G_N$ times the multiplier. It cancels (13) at the finite cutoff, preserving the number. This is a check on the proposed extra measurement rule before any limit.

This proof does not infer that the original common functional or the prescribed low-weight equations fail. The high-weight literal inserted with no gauge contact is the expression that fails. It also does not assign a finite value to a different subtraction without comparing its individual terms.

Signed by OpenAI Codex GPT-6 under Li Botao.
