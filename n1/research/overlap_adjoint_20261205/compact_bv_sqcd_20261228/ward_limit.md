# Taking the microscopic Ward rows to four-space on the weak sequence

We prove a marked version of [singlets](singlets.md) and [the mass-only variant](mass_trajectory.md). In particular the **separate** pieces of the original pure breaking [Ward (5), (17)](../ward20_current_and_defect.md), blob `b329e53892664337843c780a5750c964309e57af`, have zero limiting insertions on this domain. The spin equations give nonzero contacts. This is a construction for all compact gauge groups at **zero limiting interaction**. None of these small-$g$ replacements is made on the original interacting $SU(2)$ schedule.

## 1. Domain and normalizations

Take the spacing $a$, box length $L$ and array selection of Singlets with the extension in section 2. Use either its $t=N^{-2}$ with $\mathcal W=0$ or $g\mathcal W_3$, or (1) of Mass trajectory using no soft scalar mass. For the latter take $L^2m_N\to\infty$ or the stated common threshold $L^2m_N\to h>0$. Include the original compact collars, algebraic fermion pairs, both spin lifts on each varied link and one physical division. Work in a lifted box with the seams outside each fixed testing patch. Profiles of the variations are smooth with compact physical support there. In the matter case set $m=0$ in the first choice.

Use joint smooth compact tests of any fixed finite number of the elementary physical labels
$$
        F=F_g^{\rm face}/a^2,\qquad
        \chi=\lambda/(\sqrt2 a^{3/2}),\qquad
        u_\pm=(\phi,\bar\phi)/a,\qquad \xi=\psi/(\sqrt2 a^{3/2})
$$
and their fixed finite differences in the conventions of Singlets. Here $F_g^{\rm face}$ is the projected anti-Hermitian part of the plaquette divided by $g$. Denote the similarly scaled clover by $\bar F$. Transports in these tests stay in the fixed patch with the earlier length bound. Contract colors invariantly. The sites in the test slots may coincide under the joint smearing. All internal fields of the **one designated Ward row** below are kept at their indicated stencil sites before the limit. A product of several such unsplit composite insertions at a common point is outside this theorem.

For a smooth commuting spinor profile $\zeta$ and vector profile $T^\nu$, in the [local table](profiles_bv.md) use
$$
          z_x=\zeta(ax)/\sqrt{2a},\qquad
                  \tau_x^\nu=T^\nu(ax)/a .                                   \tag{1}
$$
Odd translation marks in (1) mean their independent coefficients. Write $Q=Q_\zeta$ and $P_T$ for the resulting field variations, $v^\nu=\zeta^T C\gamma_\nu\zeta$, $h_\zeta=\Gamma\zeta$, $B_\zeta=\zeta_+\zeta_-^T+\zeta_-\zeta_+^T$. The statement concerns three readings.

1. Apply any fixed ordered word of these field variations to elementary slots and their transports, including the mixed spin polarizations. An elementary slot remains a linear combination of fields and derivatives in the limit, as specified in section 3. Terms differentiating an external transport vanish separately on this trajectory.
2. Take one action variation $Q\rho$ in [BV (11)](bv.md#linear-source-and-scalar-row) or [matter (7)](matter_bv.md#4-pullback-to-the-interacting-lattice) against the elementary word. The individual limits are in sections 4–5. A separate marked action variation is used, with its original stencil grouping, without first replacing it by the sum of external hits.
3. Take one equation row or the second-ghost closure row of [profiles (4)](profiles_bv.md#3-weighted-identity-and-consistency) at $\tau=0$ acting on an elementary field, paired with those same tests. Section 6 identifies the ordered equation contacts, all ten spin polarizations and the extra derivatives of nonconstant profiles.

## 2. A common finite selection

First let $g\downarrow0$ at fixed $N$ in each of these additional coefficient arrays. We give the precise reason [localization](localization.md) applies, even to the differentiated weight. Split out the normalized Wilson exponential. Let $V_p$ be the plaquette matrix in the faithful representation. Set $b_p=(Q V_p)V_p^{-1}/g$ in the Lie frame. Its entries have no negative power of $g$ since each varied link carries $g$. Exactly,
$$
   Q\left[\frac2{g^2}\operatorname{Re}\operatorname{tr}_L V_p\right]
                                 =-\langle b_p,F_g^{\rm face}(p)\rangle .     \tag{2}
$$
This is real-linear on Lie directions and then extended to odd coefficients. The normalization uses $-2\operatorname{Re}\operatorname{tr}_L XY$. The constant removed from the original plaquette weight has zero variation. If the mark is on a collar instead, keep the derivative of that collar times all other factors. Each differentiated weight extends by zero and is bounded on the same closed support. The factor from the varied link is $g$. The chart estimates of Localization use only this boundedness and the Wilson exponential for domination. Thus the marked integral with that collar derivative goes to zero after division at fixed $N$, even though a logarithmic derivative need not be bounded. In (2) the retained curvature has the moment domination of Localization.

Every marked derivative of the polar sign is bounded on this compact supported band at fixed $N$. The link variation in $QD$ supplies a factor $g$. Each differentiated matter hop through a gauge variable, D-term variation, Yukawa variation and cubic superpotential variation similarly carries a strictly positive power of $g$ after expanding the field rules and expressing $F_{\rm lattice}=g a^2\bar F$. For an independent algebraic partner $QX=0$. In the mass-only variant the quadratic superpotential is of course retained. Each field variation preserves the following form of an insertion: a finite polynomial in the scaled face entries, matter columns, spinors and auxiliary coordinates with continuous link coefficients on the supported band, smooth for the next variation, and nonnegative powers of $g$. Indeed $QF_g^{\rm face}$ differentiates a link carrying $g$, and $P_T$ does so with a link tangent containing $g F_g$ instead. This also proves the assertion for an arbitrary fixed word of variations on elementary fields by induction. The fixed scalar gap and compactness hypotheses of the fixed-$N$ argument are unchanged.

For each $N$ append to the finite tests in [singlets (3)](singlets.md#2-one-selection-for-all-source-coefficients) the following tests, in the same vacuum units. Take every specified position of a mark in items 1–3, including each separated channel in sections 4–6. For item 1 take all variation lists of length at most $N$. Use individual site-component choices for the profiles, keeping the marks ordered and their polarizations. For each of these use the remaining elementary site labels or path products as in Singlets, at most $N$ of them, with each stencil order at most $N$ and each path length at most $N^2$. This is a finite list. Require the distance from its fixed-$N$ normalized limit to be less than $e^{-N^3}$ for each coordinate. One may directly use the finite-dimensional matrix integrals of Localization for these additional targets. Existence of the common small-$g$ tail follows from the preceding paragraph, including on saturated ranks. The count can be enormous, but no efficiency claim is needed. A dyadic choice satisfying all the strict tests suffices.

For any **fixed** word and fixed smooth tests the sum over sampled site components and all current factors costs a fixed power of $N$ times at most $\exp(C N^2)$ even if path entries are expanded separately. Thus this one selection permits taking the marked limits using the flat comparison. It is not legitimate to apply an unmarked diagonal to a growing list of arbitrary marked tests without such a comparison.

## 3. Elementary variations

In the flat comparison take a parallel frame on the open patch. Let $T_\mu^\pm$ translate one step, with the continued fields at the seam, $A_\mu^\pm=(1+T_\mu^\pm)/2$, $\partial_\mu^+=(T_\mu^+-1)/a$ and $\partial_\mu^c=(T_\mu^+-T_\mu^-)/(2a)$. Put $\ell_\mu=\zeta^TC\gamma_\mu\chi$. The first variations become
$$
 \begin{aligned}
 Q F_{\mu\nu}&=\partial_\mu^+ A_\nu^+\ell_\nu
                         -\partial_\nu^+ A_\mu^+\ell_\mu,&
 Q\chi&=\gamma(\bar F)\zeta,\qquad
 \bar F_{\mu\nu}=A_\mu^- A_\nu^- F_{\mu\nu},\\
 Q u_\sigma&= b_\sigma\zeta^T C \xi_\sigma,&
 Q \xi_\sigma&=b_\sigma\big(P_\sigma\gamma_\mu\zeta\,\partial_\mu^c u_\sigma
                         +m_N\zeta_\sigma u_{-\sigma}\big) .
 \end{aligned}                                                               \tag{3}
$$
There is no sum on the face indices in the first line. Set $m_N=0$ for the soft-mass choice. For $P_T F$ replace $\ell_\mu$ in the first row by $T^\nu\bar F_{\nu\mu}$. On the other physical columns use $T^\nu\partial_\nu^c$ and on the independent algebraic columns use zero. To check the first row, $(Q U)U^{-1}/g$ at the flat tuple is $a A_\mu^+\ell_\mu$. The projected face derivative is its oriented coboundary divided by $a^2$. The same computation works for $P_T$. For $Q\chi$ the factors are $(2/g)(g a^2)/(\sqrt{2a}\sqrt2 a^{3/2})=1$. The two matter coefficients use $d_\sigma/2=e_\sigma/2=b_\sigma$.

In a further variation of these rows any variation of a link coefficient carries an extra $g$. The derivative of a **scaled** face was already included in (3). Thus on elementary columns the limiting words are precisely the ordered iterates of this linear table. In the continuum replace averages by the identity and both physical differences by $\partial$. The continuum $P_T F$ is $d(\iota_T F)$, including the derivatives of the profile. To justify iteration, move fixed differences and averages on the shifted columns back to each smooth joint test. The resulting test is supported in a fixed enlargement and has uniformly bounded differences of every fixed order, by discrete product rules. Its smooth limit is the indicated transpose differential operator on the test. The elementary Fourier argument of Singlets therefore applies. The massless weighted estimates of [holonomy](holonomy.md) also apply to varying tests of this type, including at saturated tuples. The residual scalar in the critical case is retained under all these operations.

## 4. The scalar master row

In this section divide only after integration as in section 2. We write an insertion without its weight to denote a factor multiplying that density. Denote summation with $a^4$ over the testing lattice by $\int_a$. Each of the following rows in the fixed-$N$ comparison has the limit obtained by the displayed continuum substitution, in the presence of any stated elementary tests.

* The Wilson contribution (2) is $-\int_a F_{\mu\nu}\partial_\mu^+ A_\nu^+\ell_\nu$, summing over both orders of indices. The principal adjoint-spinor equation contribution is $\int_a (\gamma(\bar F)\zeta)^T C(2D_{\rm ad}/a)\chi$.
* The scalar gradient contributes $-\int_a\sum_\sigma (\partial_\mu^+ Q u_\sigma)^T\partial_\mu^+ u_{-\sigma}$. The mass contributes $-\int_a\sum_\sigma m_N^2(Q u_\sigma)^T u_{-\sigma}$, with $m_N^2$ replaced here by $L^{-2}$ for the soft choice.
* The principal matter equation contributes
$$
 \int_a(Q\xi)^T C\,\frac2a\big(D_W\xi+\mu(\xi+X')\big),\qquad
          X'=X_\psi/(\sqrt2a^{3/2}),\quad\mu=a m_N/2 .                         \tag{4}
$$
Its equation factor tends to $C(\slashed\partial+m)\xi$. In particular the two parts of this factor tend to $C\slashed\partial\xi$ and $C m\xi$, respectively. In the adjoint row the equation factor tends to $C\slashed\partial\chi$.
* The marked collar, polar link responses and all terms identified with positive powers of $g$ in section 2 go to zero separately.

Here are details ensuring these are distributional statements even at contact. A row above contains two different Gaussian species with zero mutual pairing. In the finite flat integrals with singular spinors use the saturated exterior coefficient. Off the zero set the Wick expansion has no edge internal to the row. The distinct species statement extends at zeros by polynomial continuation, for instance by multiplication with the full spin empty weight before the limit in a small positive overlap mass. More explicitly an equation factor $C(2D/a)\chi$ against one physical $\chi^T$ has ordered value $-a^{-4}\delta_{xy} I$, with no propagated line. The same holds for the full equation factor in (4) against a principal $\xi^T$, directly by left Berezin integration by parts. It is an identity of weighted words, where one sums the signed removals of the matching external slots. It works at all ranks and also with color twists. There is no derivative of $Q\xi$ in this removal. The isolated mass term uses $\langle(\xi+X')\xi^T\rangle$, given by $-D_\mu^{-1}C^{-1}/(2a^3)$ in lattice position units. The difference from the principal pair is proportional to $\mu$ by [Mass trajectory (3)](mass_trajectory.md#2-the-flat-calculation-at-a-fixed-n), with uniformly controlled smeared limit. Subtract this term from (4) to get the kinetic one. No extension of a nonlocal Dirac kernel across the patch boundary by zero is used.

For the other terms the two row legs must end on two separate elementary slots. Their momentum variables, and those of the remaining external pairs, can each be assigned to one of their own smeared endpoints. The uniform rapid decay in these independent momenta holds also for joint smooth tests. Physical differences at the row have at most polynomial multiplier growth, and the finite-volume errors with differences are bounded as in Holonomy and Mass trajectory. For the unpaired spin saturation terms one can use precisely the bounded deleted-nearest-mode expansion of Holonomy, with the smears on the external ends. The constant gauge mode costs $L^{-2}$ and all derivatives of it vanish. For the critical scalar the retained random constant gives bounded fixed moments. These estimates give dominated convergence in the external convolutions, uniformly at the row location in compact sets, followed by the row Riemann sum. In particular the extra $L^{-2}$ soft variation goes to zero. The argument is unchanged if an ordered elementary variation of section 3 was first taken on a testing slot.

By [Maxwell section 1](maxwell.md#1-local-transformations-and-the-current), [Free matter section 1](free_matter.md#1-matter-ward-equation) and [Mass trajectory (5)](mass_trajectory.md#4-mass-terms-in-the-charge-current-and-positive-representation) the sum is the current with the differentiated spin profile. Explicitly write $j_\nu(\zeta)=\sum_\alpha\zeta^\alpha j_{\nu,\alpha}$ for the sum of their gauge and matter currents. Then for an elementary word $A$ the microscopic equation tends to
$$
       \langle Q_\zeta A\rangle
           =-\left\langle\int d^4x\sum_{\nu,\alpha}
                    (\partial_\nu\zeta^\alpha) j_{\nu,\alpha}\ A\right\rangle . \tag{5}
$$
This follows here on the same diagonal as the separated rows. The finite identity applied before division is the weighted Ward identity of [BV](bv.md) and [Matter](matter_bv.md).

## 5. The pure breaking, mark by mark

Take each term of [the original (5), (17)](../ward20_current_and_defect.md), including the profile pairing $g^{-1}\sum_x z_x^T C$. In (17) the gluino mass is zero here. The matter masses do not enter this notation. With (1) and $F_{\rm lattice}=g a^2\bar F$, one curvature times one spinor in this pairing gives $\int_a$ with one remaining factor $1/a$. Consequently the following orders are for physical insertions. Rates for the difference symbols refer to the flat comparison against the smears of section 1.

1. **Product.** Write $\Delta_\pm=T_\mu^\pm-1$ in the product remainder. The signed difference of the two products is, suppressing the Clifford factors,
$$
       [(\Delta_++\Delta_-)\bar F]\Delta_+\chi
                   -(\Delta_-\bar F)[(\Delta_++\Delta_-)\chi] .
$$
Each $\Delta_\pm$ costs $O(a)$ and their sum costs $O(a^2)$ against the external slots. This gives $O(a^2)$ after the physical factor. Even the two original products separately give $O(a)$ there.
2. **Bianchi.** For a dimensionless momentum $k$ put $q_\mu=e^{ik_\mu}-1$, $A_\mu^-=(1+e^{-ik_\mu})/2$, $q_\mu^c=A_\mu^- q_\mu=i\sin k_\mu$. At nonzero frequency the forward face satisfies $q\wedge F=0$ in the flat Gaussian. Thus $q^c\wedge\bar F=0$ exactly by pulling the three averages outside. The constant curvature is also killed. One needs the antisymmetrization in the three indices.
3. **Force.** With $d_1$ the unscaled forward coboundary, the Wilson endpoint derivative in [the original (2)–(4)](../ward20_current_and_defect.md) is $E_\nu^{\rm W}/(g a^2)=-A_\nu^-(d_1^*F)_\nu$ in the flat comparison. Indeed varying a single edge by a left generator inserts its signed boundary coefficient in each incident face at a flat tuple. The minus sign is from (2), and averaging the other endpoint gives $A_\nu^-$. Thus the difference $\sum_\mu q_\mu^c\bar F_{\mu\nu}-E_\nu^{\rm W}/(g a^2)$ has multiplier on $F_{\mu\nu}$
$$
                 (1-e^{-ik_\mu})A_\nu^-
                                \big(\cos^2(k_\mu/2)-1\big) .                 \tag{6}
$$
In particular its physical order is $O(a^2)$ since $k=ap$. The weighted collar derivative in the force has an extra $g$ after the division, as in section 2. This part tends to zero separately. The Wilson force **by itself** has a nonzero continuum row and is subtracted as shown.
4. **Overlap.** On the flat adjoint spinors $2D(k)-i\sum_\mu\gamma_\mu\sin k_\mu=O(|k|^2)$ on the zone. Thus the physical mismatch is $O(a)$ on the external tests. Equivalently use the contact evaluation in section 4 and the central difference. For the rate, near $k=0$ the product with $D(k)^{-1}$ has symbol of order one in $k$, with derivatives of order $j$ bounded by $C_j|k|^{1-j}$. After the physical covariance and difference factors this is bounded by $C a |p|$. The shifted AP sum against a rapid external transform obeys the same bound after summation. This step uses that the flat adjoint tuple acts trivially and gives the actual AP grid.
5. **Cubic.** The link derivative of $D$ is a bounded smooth insertion at fixed $N$ on the supported band. The coefficient in (17) after division is $O_N(g)$, so this mark vanishes by the selection. No coincident continuum Fierz replacement has been used.

The estimates in items 1 and 3 follow by retaining the indicated extra ordinary differences on the external pairings in section 4. The physical lattice divergence of the clover current itself converges by summation by parts on the profile. This proves the stated separation. There is no analogous deduction here for a coupling for which the differentiated polar response survives the fixed-box stage.

## 6. Closure and equation contacts

For one spin profile the limiting squares on fields, before subtraction by the BV row, are
$$
 \begin{aligned}
 Q^2 F&=-d(\iota_v F), & Q^2u_\sigma&=-v\cdot\partial u_\sigma,\\
 Q^2\chi&=-v\cdot\partial\chi-h_\zeta h_\zeta^TC\slashed\partial\chi
       +\gamma^{\mu\nu}\zeta(\partial_\mu\zeta)^TC\gamma_\nu\chi,\\
 Q^2\xi_\sigma&=-v\cdot\partial\xi_\sigma+
          2P_\sigma B_\zeta C(\slashed\partial+m)\xi
       -2P_\sigma\gamma_\mu\zeta(\partial_\mu\zeta)^TC\xi_\sigma .
 \end{aligned}                                                               \tag{7}
$$
Indeed the first row follows from the pointwise bilinears of [BV (8)](bv.md#3-the-quadratic-antifield-is-fixed-by-the-full-spin-symbol) and [Matter (4)](matter_bv.md#3-on-shell-square-and-the-classical-bv-equation). In the two lower rows the terms without differentiated profiles are precisely Maxwell (3) and Mass trajectory (6). In the gauge row $Q\bar F$ differentiates $\ell$ before multiplication by the output $\zeta$. In the matter row the profile from $Q u_\sigma$ is differentiated and $b_\sigma^2=-2$. This yields all terms in (7).

Using the sign **inside** the overall minus of [Profiles (4)](profiles_bv.md#3-weighted-identity-and-consistency), the additional equation terms in the physical spinor rows are
$$
 \begin{aligned}
       &\frac2a h_\zeta h_\zeta^TC D_{\rm ad}\chi
                   \ \longrightarrow\ h_\zeta h_\zeta^TC\slashed\partial\chi ,\\
       &-\frac4a B_\zeta C\big[D_W\xi+\mu(\xi+X')\big]
                   \ \longrightarrow\ -2 B_\zeta C(\slashed\partial+m)\xi .
 \end{aligned}                                                               \tag{8}
$$
The coefficients follow from $4(\Gamma z)(\Gamma z)^T$ and $-8 B_z$ under (1), dividing the rows by the corresponding field scale. The convergence is the contact calculation of section 4. Thus the extra equation terms in the **raw square** (7) against a following principal spinor are respectively $+h_\zeta h_\zeta^T\delta$ and $-2B_\zeta\delta$, with identity on internal indices. Equation (8) cancels these contacts, including their ordered removals in longer words.

Finally $2P_{v(z)}$ in the finite table gives exactly $P_{v(\zeta)}$ in the physical limit. The residual bracket on an individual link from [Profiles section 3](profiles_bv.md#3-weighted-identity-and-consistency) contains $g^2\ell^2$ in lattice units. Even on a scaled face it retains one factor $g$. It vanishes by the same marked selection. The first row of (7) therefore cancels entirely, and the remaining spinor terms of the corrected square are exactly the two differentiated-profile terms. They are generally nonzero and vanish on a constant plateau. Polarizing $\zeta$ gives all ten commuting-ghost coefficients, or the two cross orders for independently prescribed profiles. All conclusions refer to the specified weighted and smeared readings of the microscopic rows. A limit of untested local coefficient functions on arbitrary field configurations would be a stronger and different claim.
