# Incoming boundaries on the physical associated graded

**Theorem.** Under the field hypotheses of [First §1](../reduced_differential_20261228/First.md#1-statement-of-the-field-comparison), the cohomology of the physical differential on the single grade $\beta=42$ at $(n,w,c_{\rm ph})=(9,33,2\bmod 4)$ is **zero in every opposite spin**. In particular all eleven derivative scalars of the first comparison disappear. The same vanishing at $(17/2,67/2,1\bmod4)$ follows from First and [Character](Character.md) alone.

Here $q$ lowers $n$ by $1/2$ and charge by one. At $\beta=42$ the three assigned field tops for the first assertion are $65/2,33,67/2$ in that order. We take the associated graded of the field complex before taking cohomology. We retain the state, regulator, order of limits and analytic inputs of First. The result does not compute a cohomology of coincident products.

## 1. A rank comparison at two different scales

Use the fixed filtered cancellation of First §2 through any sufficiently large finite $L$, with $M=a_l^{-1}$ and $\epsilon=1/100$. In particular the finite reduced space, the coordinates on it and the complements are common to all operations in the argument. Use $H^r_h(\delta;j)$ and the jet conventions of [the overview](README.md). A superscript or subscript $l$ below refers to the normalization level. At fixed $N$ the free comparison group at length $r$ is
$$
      E_{N,r}=\bigoplus_{h\ge0} H^r_h(\delta;N-2h),\qquad
      \beta=3N/2,\quad 2n=N-r,\quad c_{\rm ph}=-r\bmod4 .
$$
Delete constants as in First. The number $h$ is a grading of this comparison only.

Use the list algebra and evaluation $E$ of [Shears](Shears.md), with $C=p_2J_1-p_1J_2=C^0$ at order zero. For $\rho\in\mathbb C^\times$ form the odd derivation
$$
        D_\rho S=0,\qquad D_\rho J_i=p_i S,\qquad D_\rho B=\rho C,      \tag{I1}
$$
commuting with the formal translations $p_i$. Its square is zero by commuting partials. Evaluation of every generator and every variation is $\delta$-closed. Define $I^\rho_{r,h,j}$ to be the span in $H^r_h(\delta;j)$ of $[ED_\rho F]$, with $F$ a list of counts $(r-1,h+1,j-2)$. Inadmissible spaces are zero. This definition makes sense even for lists with $EF=0$. It never applies a derivation to a class modulo relations.

**Comparison.** There is a single $\rho\ne0$ at the chosen cutoff for which the physical dimension in question is bounded by
$$
      \sum_h\dim\big(H^r_h(\delta;N-2h)/I^\rho_{r,h,N-2h}\big).       \tag{I2}
$$
One can take dimensions on any opposite-spin isotypic component on both sides. An index-independent value of $\rho$ is unnecessary. [The filtered shear argument](Ratios.md) bounds the product part of the quotient uniformly in this constant.

Indeed, [Product §1](../reduced_differential_20261228/Product.md#1-the-shell-transfers-the-curl-lower-bound-before-division) gives exact equalities on the reduced inputs
$$
   T_l S=0,\qquad T_l J_i=\alpha_l p_i S,\qquad T_l B=\gamma_l C^0,
   \qquad |\alpha_l|\gtrsim M^{-4\epsilon},\qquad
   \gamma_l/\alpha_l\longrightarrow \rho=-u/v\ne0 .                  \tag{I3}
$$
The two constants $u,v$ use the two assigned shell matrices there. This proof needs only a nonzero ratio. The [two-product test](Scale.md) subsequently determines it. In particular $T_l C^0=0$ eventually by $T_l^2=0$. In contrast First (3) gives $T_l/(-\zeta_l)\to\delta$, with $\alpha_l=o(\zeta_l)$ by Product. Ordinary rank comparison at this larger scale alone cannot see the columns of (I1).

For each finite list $F$ with assigned $N,r$, construct a bounded reduced input $V_l(F)$ of the assigned weight and charge, through its assigned filtration bound. We claim
$$
          V_l(F)\longrightarrow EF,\qquad
          \alpha_l^{-1}T_l V_l(F)\longrightarrow ED_\rho F.         \tag{I4}
$$
Use the following two steps.

* For a translated generator $p^A G$, take $\pi_l P_l^A i_lG$, where $P_{i,l}=M^{-1}I_l^{-1}p_i I_l$ denotes the normalized translation **before** projection to survivors. Divide by $A!$ for a Taylor coefficient. By the two exact chain identities of First §2 and commutation before projection, its variation is $\pi_l P_l^A i_l T_l G$ with the same factorial convention. The translation maps converge to the free shifts and act as the formal derivatives on the color invariants. This proves (I4) for these inputs by (I3). The degrees of all intermediate operations fit by assigning a unit rise in $N$ for each translation.
* Choose any fixed binary bracketing of the list. For two sublists use the bilinear matrix of the centered two-ball expansion in First §3, with $i_l$ on both inputs and $\pi_l$ on the output. Retain the sum of the assigned weights and charges. Write $P_l^0$ for this reduced product and $P_l^1,P_l^2$ for the two separate assignments with one field top raised by $1/2$ and its weight and charge shifted by $q$. For bounded reduced inputs $A_l,B_l$ of fixed parity, First (6) gives
$$
 \frac{T_l P_l^0(A_l,B_l)}{\alpha_l}
   =P_l^1\left(\frac{T_l A_l}{\alpha_l},B_l\right)
     +(-1)^{|A_l|}P_l^2\left(A_l,\frac{T_l B_l}{\alpha_l}\right)
     +O(M^{-1+9\epsilon}).                                         \tag{I5}
$$
Here the estimate **before** division is $O(M^{-1+5\epsilon})$. The inputs to the two varied matrices in (I5) are bounded by induction. Each matrix converges ordinarily to the free product on the limiting jet representatives by the moment conditions and absence of contractions. This proves (I4) at the next node. No ratio of a product convergence error to $\alpha_l$ occurs. In particular this construction makes no choice of an associative multiplication on a physical diagonal.

Use linear combinations for lists with several terms. For a spin projector apply it to the resulting input, since the exact reduced differential commutes with that action. Now pass to the quotient by the lower filtration in (I4). This is valid because $T_l$ is filtered, including on the lower part of the input. Both limits in (I4) already have the assigned grade when nonzero.

For clarity, take ordinary incoming columns divided by $-\zeta_l$ whose limits form a basis of $\operatorname{im}\delta$ in the middle space. Adjoin incoming columns from (I4) divided by $\alpha_l$ whose limits represent a basis of the indicated sum of $I^\rho$ in cohomology. The union is independent in the limit, hence for all sufficiently large $l$ by a nonzero minor. These are genuine boundaries at every such level even if some unvaried inputs tend to zero. For the outgoing rank keep just the ordinary columns divided by $-\zeta_l$. Subtract both lower bounds from the dimension of the middle space, using square zero. First §2 cancels the free pairs on this very quotient. This proves (I2) without a splitting by $h$ at finite level.

## 2. All 1597 directions

At $N=28,r=10$ [Character](Character.md) supplies the following spanning products.

* For $h=0$ there are 1592 independent classes spanned by five $S$ jets. Each product has a factor $p^A S$ with $|A|>0$. Working in ordinary derivatives, replace it by $p^{A-e_i}J_i$ for any $A_i>0$. The variation of this list is exactly the given product. Divide by the original factorials if using Taylor coefficients.
* For $h=2$ there is one spin two of dimension five, spanned by $B$ times such products at $j=24=c(10)$. Use the same replacement, writing the list as $BF$. Its extra variation is $\rho C F$. Every term is $\delta$-closed. The extra term restricts to zero on the common color axis with $b$ constant since $C=c_1\cdot b_2-c_2\cdot b_1$. By [Minimum](Minimum.md) it is a boundary. Thus $[ED_\rho(BF)]$ gives the required class for every nonzero ratio.

There are no other summands. In both cases the incoming lists have $N=28,r=9$. The extra rank in (I2) is exactly $1592+5=1597$. This proves the theorem.

## 3. A general consequence at minimum cost

Equation (H6) of [Hamiltonian §3](Hamiltonian.md#3-which-minimum-images-lift-to-bilinear-products) holds with $D_\rho$ in place of $D$ because the restriction kills $C$ and every derivative of it when $b$ is constant. The same primitives therefore realize all the incoming Hamiltonian images for every ratio. At a fixed $N,r$ for which $N-2h=c(r)$ this summand contributes at most one scalar to (I2) at $(r,c(r))=(2,2),(5,8),(7,14)$ with $r+h$ even, and zero otherwise. Other even counts must still be treated at their own costs. This bound does not establish the survival of any of the three lines.
