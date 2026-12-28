# A linear Yukawa coupling on a selected real orbit

Here one can use the original summed spinors, the linear Yukawa interaction, the original bosonic hopping and full moment potential. We tune **one number** in the action and use the scalar orbit pin of [Reduction (2)](higgs_reduction.md). The choice $y_R$ is independent of $g$ and does **not** keep the microscopic classical value $g/\sqrt2$. The construction is useful for the interacting residual sector precisely because the unbroken normal matter is neutral, so this tuning leaves no missing charged Yukawa coupling in that sector.

## 1. Criterion and construction

Let $w\ne0$ be a real principal point, $H=G_w$, $T=\mathfrak g w$, $W'=T^\perp$, $k=\dim T$, $m=\dim W'$ and $L:\mathfrak m\to T$ as in Reduction. Assume $H$ fixes all of $W'$. Put
$$
 \begin{gathered}
   B_w=(L^*L)^{1/2},\qquad d_w=\det B_w,\quad
   \mathfrak f=\mathfrak m^H,\quad
                \mathfrak p=\mathfrak m\ominus\mathfrak f,\\
               B_w|_{\mathfrak p}=\sigma I,\qquad \sigma>0 .
 \end{gathered}                                                     \tag{1}
$$
If $\mathfrak p=0$ any $\sigma>0$ works. The condition holds in particular if the nonfixed isotropy representation is irreducible over the reals, by the invariant eigenspaces of a symmetric intertwiner. It can also hold with many copies of the same charged representation. Take
$$
  y_+=y_-=y_R=(R\sigma)^{-1},\qquad \mathcal W=0,\qquad
             \text{pin } t R^2 F(\phi/R).
                                                                    \tag{2}
$$
The gauge coupling $g>0$ is unchanged. There is no spectral modification or scalar determinant factor in (2). In the background $Rw$, the nonfixed heavy fermions are exactly the unit pair of [Paired mass (1)–(2)](paired_mass.md), and the fixed heavy ones have masses the eigenvalues $b_j$ of $B_w|_{\mathfrak f}/\sigma$. Define
$$
 \begin{split}
  D_{\rm fix}&=\prod_{j=1}^{\dim\mathfrak f}
                       \det\big(D_0+(1-D_0)b_j\big)>0,\\
  \mathcal N_R&=D_{\rm fix}
       \left[\left(\frac{\operatorname{vol}H}{\operatorname{vol}G}\right)^3
            \pi^k\left(\frac{\sqrt{2\pi}}{2g}\right)^k
                                    R^{-4k}d_w^{-4}\right]^{V}.
 \end{split}                                                       \tag{3}
$$
Here $D_0$ is the full free single-color AP matrix on the lattice. In particular the first line of (3) is **not** raised to another power of $V$.

Let $\rho^{\rm pure+free}_{H,t}$ denote the unbroken pure $H$ density times the entire $m$-fold complex scalar and spinor neutral theory at scalar mass squared $t$. The density includes all the independent algebraic spinors. Use the original gauge, profile and SUSY source table of [Moving-frame BV](higgs_reduction_bv.md), with the actual new action weight on the left. Its gauge and SUSY velocities are the original ones even though their variation of the weight at this tuned coupling has a different defect. In particular at finite cutoff the action is not assumed supersymmetric. Write $\Pi_R$ for the same frame projection as there **without** numerical normalization.

**Theorem.** At fixed lattice with fixed $g$ and fixed $0<t\le1$, as $R\to\infty$,
$$
 \begin{split}
    \mathcal N_R^{-1}\Pi_R(\rho_{R,t}e^{S_G})
      &= \rho^{\rm pure+free}_{H,t} e^{S_H}+O_t(R^{-1}),\\
    \mathcal N_R^{-1}\Pi_R\Delta_G(\rho_{R,t}e^{S_G})
      &= \mathcal N_R^{-1}\Delta_H\Pi_R(\rho_{R,t}e^{S_G})\\
      &=\Delta_H(\rho^{\rm pure+free}_{H,t} e^{S_H})+O_t(R^{-1}).
 \end{split}                                                       \tag{4}
$$
Use the inner cutoff and smooth integral norms of that note. For $s=t^{-1/2}\to\infty$, $R=s^\gamma$ with any fixed $\gamma>1$, the same estimates hold in [the strong norms of Soft BV](higgs_soft_bv.md#3-strong-version-and-scope) with the errors bounded by $C s/R$ **after multiplying both sides by $t^m$**. Fixed polynomial weights in (3) of [Soft](higgs_soft.md) are allowed. The analogous empty absolute-Pfaffian integral converges after the same normalization, even taking the absolute value before the heavy integration. In particular the original undivided empty coefficient is nonzero for large $R$ in either prescription, and the absolute to signed ratio tends to one. The remaining gauge-source statement includes the insertions which saturate chiral zero modes of the unbroken gluino.

**Proof.** Use the coordinates, exact site volume (7) and estimates (8)–(9) of Soft. In the real polar identification $T\simeq\mathfrak m$ the large-theory Yukawa row is
$$
 \left(\begin{array}{cc}
                -i B_w/\sigma&0\\0&0
        \end{array}\right)
            +O\big((|u|+|c|)/R\big)
$$
in rows $\mathfrak m,\mathfrak h$ and columns $T,W'$. The error is $O(s/R)$ with fixed polynomial losses in the controlled variables by Soft (6)–(9). There is **no** scaling of any odd column and no division in a singular basis. Inside the tubes all entries and their required derivatives have these comparison bounds. Since $\mathfrak h W'=0$ the strong derivative argument of Soft BV applies also to the source table. Its gauge-ghost correction is still (3) of that note. Nothing in the finite chain identity uses the relation between $y_R$ and $g$.

The real polar transformation intertwines all $H$ transports. At the limiting links each broken block thus gives exactly (2) of Paired mass. On $\mathfrak p$ it is one independently of the links, including at $D=0$ or $1$ on some modes. On $\mathfrak f$ it gives $D_{\rm fix}$. Because the restriction is real, the normal principal and algebraic spinors have their ordinary separate laws. The limiting projected sources depend only on the unbroken fields and the normal variables. The heavy Gaussian integrals from the exact site Jacobian, the four link volumes and the $D,X$ Gaussian integrations give the remaining factor of (3). In particular there is no $R^{4kV}$ from the odd sector to cancel the link cost. Positivity of the surviving empty integrand follows from [Regulator (4)](regulator.md), and is strict near identity. The free scalar normalization times $t^m$ is bounded above and away from zero as $t\downarrow0$ by its single constant mode per complex field. These facts give both the signed and absolute statements in the tubes.

Outside the tubes the pin or a bond pays $c(R/s)^2$ or more in the exponent. After division by (3) all remaining costs are bounded by fixed polynomials in $s,R$ for the stated fixed-volume prescriptions. For example use the original Gaussian in distance to the compact orbit and the polynomial entries of the fermion action, reserving half the scalar energy. They are negligible at fixed $s$ or for $R=s^\gamma$ with $\gamma>1$. This last estimate is the reason for the indicated power condition in the joint version of this theorem. It is not required in the different normalization of Soft (2). Choosing $1<\gamma<2$ makes the extra scalar force relative to the original soft mass tend uniformly to zero, as shown in Soft. This does not make $y_R$ approach $g/\sqrt2$ at fixed $g$.

## 2. Classical groups and sizes of the masses

Use $W$ consisting of $f$ columns over $\mathbb F=\mathbb R,\mathbb C,\mathbb H$ for the defining action of $O(d)$ or $SO(d)$, $U(d)$ or $SU(d)$, or $Sp(d)$ respectively. Take $w$ to have top block $r I_f$ and zero lower block, $r>0$, and $1\le f<d$. The stabilizer acts on the last $l=d-f$ coordinates and fixes the real normal by [Residual modules](higgs_reduction_limits.md#1-the-residual-modules). Write the matrix metric as $-c\,\operatorname{Re}\operatorname{tr}_{\mathbb F} XY$, using the real part of the quaternionic trace for $\mathbb H$. For the defining faithful choices in [Regulator](regulator.md), $c=2$ on $\mathbb R,\mathbb C$ and $c=4$ on $\mathbb H$ by complexification of the quaternionic matrix. These formulas also apply with any constant multiple metric.

For a broken off-diagonal generator made from a lower block $Z$ and upper block $-Z^\dagger$, its squared norm is $2c\|Z\|^2$ and $\|Xw\|^2=r^2\|Z\|^2$. These blocks are orthogonal to all remaining broken directions for both metrics. All nonfixed directions are among them and
$$
                     \sigma=r/\sqrt{2c}.
$$
For orthogonal, full unitary and symplectic groups the remaining broken directions are the upper skew-adjoint block, giving $b_j=\sqrt2$. Their real multiplicities are $f(f-1)/2,\ f^2,\ f(2f+1)$ respectively. For $SU(d)$ the traceless upper block gives $\sqrt2$ with multiplicity $f^2-1$. The remaining fixed diagonal $i\operatorname{diag}(a I_f,-fa I_l/l)$ has squared norm $c f a^2 d/l$ and squared action norm $f a^2 r^2$. It gives
$$
                              b_{\rm diag}=\sqrt{2l/d}.
$$
When the last group acts trivially on some or all off-diagonal blocks, the extra fixed masses there are one and cost no determinant. For spin covers use the actual covering stabilizer and its Lie algebra, with the chosen scalar multiple of the invariant vector metric when that metric is used. The Lie action and polar ratios are unchanged. These formulas include arbitrarily many colors $d$ and flavors $f<d$ with the stated common length. For unequal column lengths the simple single-parameter tuning need not meet (1). In particular one must not use the same argument for a generic collection of charges or assume that a generic adjoint Cartan element has equal root magnitudes.

## 3. Physical consequence

Take the conditional pure $H$ construction under the hypotheses of [Residual limits section 3](higgs_reduction_limits.md#3-a-conditional-interacting-sector-with-massless-matter), in particular for $SU(d)$ with $1\le f\le d-2$. At each prescribed cutoff and $g_j$, choose $t_j=n_j^{-2}$ for the neutral scalar limit and choose $R_j$ sufficiently large by (4) before proceeding to the next cutoff. The factor $\mathcal N_{R_j}$ cancels in every normalized coefficient. This gives the entire product conclusion (3) there, including the unbroken gluino insertions and the finite source comparison. The tunable linear vertex and the pin are explicit microscopic choices. In the selected sector the unbroken coupling, the normal kinetic coefficients, the free transformations and both physical supercharge normalizations are unchanged. The unbroken interacting result is subject to exactly the pure hypotheses cited there.

A second option is to keep the original coupling $g/\sqrt2$ and use [Unit mass (1)](unit_mass.md) with a fixed threshold on the **pinned** real orbit. The same proof of (4) then uses $C_{G,H}^V$ of [Reduction (4)](higgs_reduction.md) in place of (3). At fixed $t$ the large cluster has masses one and restores the power $R^{4kV}|y_+|^{4kV}d_w^{4V}$ through $J_b$, the light cluster goes to zero since $H$ fixes $W'$, and the phase is identically one. No condition of equal nonfixed masses is needed for this second option. This is an alternative preserving the bare coupling and the chiral identities, with a nonlinear vertex. At fixed $t$ use the inner spectral estimate of Unit mass (5)–(6) and the rapid $R$ tails of Reduction. We do not invoke the joint-mass rate above for that second prescription here.

See [the tuning replay](check_unit_tuning.py) for the rank and mass table, a nondegenerate case where a single tuning fails, and the unprojected heavy determinant.
