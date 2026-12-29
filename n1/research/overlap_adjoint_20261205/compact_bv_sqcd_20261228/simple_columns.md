# Interacting local fields for simple color

We extend the fitted history to arbitrary finite lists of gauge-invariant local fields of the pure theory. The change of chiral group requires a choice of the raw representatives. The proof also specifies what is uniform in the list length. For the normalization of the resulting functional see [the vacuum estimate](simple_vacuum.md).

## 1. Hypotheses and conclusion

Use [Start](simple_start.md) and [Flow](simple_flow.md), including their inputs at `b8782eb193ecc56ccdfa9abe3ed986b3ac96e782`. In particular $G$ is compact, simply connected and simple. Let $m=2h^\vee$, $d=\dim G$ and $l=\dim L$ for the faithful link representation. For estimates involving marks use the proofs below with the same November inputs. We use them at their indicated powers of the ratio and with their full cover reserves and sign conventions. We check the changes in those proofs here. No comparison to a fixed-order trajectory is needed.

| Name | Input |
|---|---|
| Fields | [Radial readings (1)–(5) and coefficient spaces (11)–(19)](../overlap_fields_all_dimensions_dec25.md) |
| One step | [Fixed marks sections 2–6](../overlap_order_marks_dec26.md), [first birth sections 1–3](../overlap_division_birth_dec25.md), [connected estimates](../overlap_division_connected_dec24.md) |
| Columns | [Linear estimate, triangular system and ordered inverse (1)–(10)](../overlap_schedule_columns_dec26.md) |
| Products | [Anchors, connected products, subtractions and different starts (1)–(12)](../overlap_schedule_products_dec26.md) |
| Derivatives | [Translation module (2)–(8)](../overlap_schedule_derivatives_dec26.md) |
| Charge | [Equivariance sections 1–4](../overlap_schedule_charge_equivariance_dec27.md) |

Use the schedule of Flow and spacings of [Vacuum](simple_vacuum.md). In choosing thresholds at an order $j$ include all the constants below for the finite lists used by Columns and Products through that order. Choose them in the order specified there. Translation complements, slot bases, invariant tensors and compact representatives are fixed in advance. The physical length unit is $n_0a_0=1$.

**Conditional result.** On this one history there are local columns and ordered inverse matrices obeying Columns (1)–(10), and one graded prescription for all sublists obeying Products (1)–(12), with the following changes.

* The fields at weight $w$ are all the pure $V_w$ of [Jets](jets.md), with arbitrary invariant tensors of this $G$. Positive total derivatives can equivalently be imposed by the prescription in section 4 below. We keep all field equations. The engineering dimensions of the curvature and gluino are $2$ and $3/2$.
* In the physical metric of [the current](simple_current.md) take $g_*=\sqrt{2l/x}$ as the reference coupling. Use the geometric connection in expanding in radial coordinates, then express it in the basis used in the readings. The change of orthonormal basis from $(\, ,\,)_0$ of Start to the physical metric multiplies the **components** of a fixed connection by $\sqrt{2l}$. The spinor is the raw, canonically normalized spinor in its own orthonormal coordinates. Match the color labels of the two bases along the same rays. Besides these fixed coordinate changes and factors in the polynomial, conversion per unit volume at the reference level $r$ is $a_r^{-w} t_r^n h_r^k$ on a type with $n$ linear curvatures and $k$ spinors. In particular a curvature in the physical basis divided by $g_*$ costs $\sqrt x$ times that curvature in the reading basis. One can also use the reading metric throughout and transform the coupling with it. This convention leaves the microscopic coefficient $g_0^2=2l/\beta_{\rm bare}$ unchanged.
* The action of $\mathbb Z/m$ on the centered letters of the two chiralities has characters $+1,-1$ in additive notation. Every contribution to the subtracted exponent carries the sum of the charges of its labels. This includes all profile derivatives. Its scalar part requires charge zero modulo $m$. The compact Chevalley involution $\iota$ acts on the full tensors, including $\iota$-odd fields. In particular no $\iota$-odd triple tensor can be discarded in a general source list.

These are assertions about the actual array operations on the fitted density. They include arbitrary coincidences and a change of the starting level of the marks on the *same* density. Their analytic status is conditional on the cited estimates. They give no comparison of arbitrary finite renormalizations of a source.

## 2. Color and the linear estimates

The lowest nonconstant weights are $3$ in even parity and $7/2$ in odd parity. A single curvature or spinor jet has no invariant color vector. A pair of each allowed kind can use the invariant metric. These facts use simplicity. In particular using these lower bounds for a group with a free photon would be incorrect.

At order $j$ all expressions in the independent radial coordinates are finite-dimensional. Embed color in the faithful matrices and project the skew clover orthogonally to $\mathfrak g$, normalized to give the linear curl on one constant curvature. The proof in [Jets section 1](jets.md#1-the-input-spaces) gives the exact lower zeros, the top readings and bounded compact representatives of Fields for every weight. Use centered differences, with symmetrized order, for the stencils. The block of fixed $n,k$ at the top uses independent linear coordinates, and the terms with more than $n$ curvature arguments at the same weight carry $t_s$ to the excess power. They can use all Taylor coefficients of the projected clover. Matrix multiplication of two Lie elements need not stay in the Lie algebra. Only bounded multilinear maps and the equivariance of the projection are required. The projected clover is equivariant for $\iota$ as well, by the intertwiner in Start section 3. Choose the lifts as in section 3 below.

Here are the checks for the linear step, with output order $D=J_s$, incoming index $j=J_{s+1}$ and ratio $R=L_{s+1}$. Write $C_j$ for a bound fixed before $R$ at the relevant orders and $C'_j$ for one fixed after the ratio. The latter can enter a small term paid by the delay. Use the full incoming order if greater than $D$, and the lower orders $P=D-2$ for moments, $D+1$ for derivatives, where allowed.

1. A raw term has fixed support for a fixed type and stencil. The paths on the good part have the bounds of One step. At the physical start the unmasked bad part costs $C_jt_N^{-n}$ with a failed-site factor $e^{-c'_j S_N^2}$. This is absorbed at the same stage as the flag costs of Start. At the retained start keep the actual masks. Differentiated paths use the norm of real orthogonal parallel transport and the placement bound of Start section 4. A product of a bounded number of differentiated clovers or fitted color tensors makes a finite change in the constant, independent of the period and of the starting depth.
2. In the estimates with one distinguished occurrence, each growth by a regular unmarked term, a wave difference or a flagged change has the same reserve and gain as in Flow sections 3–4. Moving the anchor in the prescribed orders still costs at most a polynomial of degree $P(D+2)$ in one plus the joined diameter. The combinatorial factors for rooted lattice hits are unchanged. The open spin costs are $C_jR^{-3/2-i}$ with $i$ differences and each contracted pair uses the same two gains of Columns section 2. In a path or an index sum use operator norms on the $4d$-component blocks or the full column norm before estimating the open components. The costs of changing norms per exposed slot are fixed and may be included in the open constant and in the required initial slot weight. For unbounded slot number the reserve geometrically absorbs the two choices for a contracted pair. There is no factor growing like $d$ to the length of a path. Thus the nonprincipal errors have the bounds $R^{-j-2}$ after delay or $C_jR^{-j-3}$ for the distinguished contraction. Long entries with cover $n\ge\lceil R^{1/3}\rceil$ use $R^{j+2}e^{-cn}\le n^{3(j+2)}e^{-cn}$. For $3k/2\ge w$ the open-slot costs alone suffice by enlarging the lower bound on the ratio for each $j$.
3. In the remaining Taylor comparison all slot counts are bounded. The deterministic gauge derivative on the flat slice is the scalar row of November Theorem 8.1 tensored with $1_{\mathfrak g}$. The spin symbol uses $1_d$. Expand in successive differences as in Columns section 2. A degree-$i$ gauge argument costs $C_jR^{-1-i}$, a degree-$i$ spin argument $C_jR^{-3/2-i}$. Remove the exact gradient of a polynomial gauge argument with the root-fixed gauge identity. In normalized coordinates a positive derivative of the gauge vector beyond the flat difference has a factor $t_{s+1}$ by the differential of multiplication in the group chart. It costs $C'_j(1+b_{s+1})^{C'_j}t_{s+1}$ and can be paid by delay. The remaining polynomial of degree $i$ comes from a linear curvature of degree $i-1$ by radial integration. The degree-zero gauge argument is pure gradient. The isolated first gauge differential at zero slots and the zero-link value with one slot vanish by color as above. Hence a gauge remainder with zero slots costs at most $C_jR^{-D+1-2}$, one with one slot costs $C_jR^{-D+1-3/2}$, and a slot remainder with one curvature costs $C_jR^{-3/2-P-2}$. With two or more slots the bounds for these two remainders are $C_jR^{-D-2}$ and $C_jR^{-D-1}$. The integral remainder at $D+1$ arguments has the same available powers. These are the last allowed weights in Columns. Antisymmetric ordered derivatives that produce a commutator are retained at their full weight.

Consequently for zeros below $w$ the one-child linear step including its extracted value costs $C_jR^{-w}$ through $w=D+1$ in even parity or $w=D+1/2$ in odd parity. Subtract the compact representative of the first eligible reading to get the next gain. For the leading reading the gauge potential and total slot degrees needed are at most $D-3$. The unwanted aliases vanish to these orders. Changes of origin and derivatives of Fourier multipliers give strictly lower polynomial degrees annihilated by the lift. The block after extraction of $R^{-w}$ is
$$
       H_w|_{n,k}=(t_s/t_{s+1})^n(h_s/h_{s+1})^k
                       \quad\text{up to } C_j/R,                   \tag{1}
$$
with the same error on the lower readings. This verifies both lines of Columns (2).

For the profiles use $\rho_s=b_s^2 a_s$ with $R^{-1}\le\rho_{s+1}/\rho_s\le4/R$. A Taylor term of degree $i$ costs $(4/R)^i$ and lowers the required zero order by $i$. On the remainder use the first possible weight and the spare cover. This is Columns (3). The solution by increasing total weight, then by downward level, now applies to all the color coordinates. To see the role of the order of choices, fix the compact representatives, their bounds and those of the finite triangular solutions before each ratio. The full norm of the averaged input after multiplication by $R^w$ is at most $C_j(1+K(j)/R)$ when the column bound at input is $K(j)$. One first bounds the compact part at the output weight and chooses the column bound there, then makes all the costs involving a further column small with the ratio at the incoming order, as in Columns (5). The two orders across an increase are neighbors. This uses the exact leading term in (1) and $\|H_w^{-1}\|\le2^k$ in type norms. A bound with a constant larger than one iterated on the entire column would not suffice.


## 3. Preserving more than the inversion sign

Write $S_\alpha X_\pm=e^{\pm i\alpha}X_\pm$. A charge calculation based just on signed permutations as in Charge Lemma 3 preserves the parity of the number of negative spinors when the slot count is fixed. This gives charge modulo four. For $G=SU(3)$ the two scalar types $(X_+^TC X_+)^2$ and $(X_+^TC X_+)(X_-^TC X_-)$ with colors paired have the same inversion sign and the same number of slots. Their charges $4,0$ differ modulo six. Both are nonzero in the exterior algebra. Pairing the first type with its reflection is also compatible with an even scalar symmetry. Thus the inversion argument alone does not establish the needed assertion.

There is a direct remedy. Write $P_w^0$ for the reading on the chiral components of the slot polynomials alone, leaving the gauge and profile tests unchanged. On all polynomials of degree at most $r$, the joint map from free test spinors to the components actually seen by plus and minus slots has the form
$$
     H=1+\sum_{1\le|\beta|\le r} A_\beta\partial^\beta ,\qquad
     H^{-1}=\sum_{i=0}^r (1-H)^i.                                  \tag{2}
$$
For the two rows of $H$ use the appropriate two complementary tests of the band, each restricted to its slot chirality. The constant blocks there are the two chiral identities. The matrices $A_\beta$ can exchange chiralities. Formula (2) follows from the Taylor expansion at zero momentum of the free kernels, componentwise on color. Its tensor powers, antisymmetrized on the total arguments, give a unipotent triangular change of the lists at each fixed profile monomial. One uses the filtration by **total** polynomial degree of all the slots, so all lower terms are in the list. This applies to a downward-closed list at each profile, in particular after removing the single pair $(w,0)$ from the list through $w$. It follows that
$$
       \ker\mathcal P=\ker\mathcal P^0,\qquad
       P_w|_{\ker P_{<w}}=P_w^0|_{\ker P_{<w}} .                     \tag{3}
$$
The kernel statement refers to the full lists just specified. Individual readings on unrestricted arrays need not be equivariant. No bound on the inverse of a formal infinite jet substitution is needed.

Take any compact lift of section 2 that keeps $k$ and signed symmetry. Replace it on each $k$-slot summand by
$$
      \mathsf G'_v=\int_0^{2\pi}
           S_{-\alpha}\mathsf G_{S_\alpha v}\,\frac{d\alpha}{2\pi}.     \tag{4}
$$
Here the action on fields counts their formal chiralities. The unprojected chiral tests intertwine the action exactly. By (3) the lower zeros and leading identity survive for every integrand. The integral just selects equal integer charges, and a cyclic sum of length $2k+1$ also gives (4). Spin reflection normalizes this circle, allowing antilinearity on the coefficients, and $\iota$ commutes with it. Thus all signed symmetries survive. One may impose $\iota$ equivariance by averaging with the conjugate lift. The space of stencils with their tests is invariant under these operations. They are local and do not increase the required orders. Formula (4) uses the formal **integer** charge without assuming a continuous symmetry of the dynamical state.

At a general unmarked step only use $\alpha=2\pi/m$. In the notation of [Start (2)–(3)](simple_start.md#2-occupied-rank-and-the-correct-cyclic-average) the implementing operator on the occupied space has exponent $i\alpha(N_{\rm occ}-2dV)$. Creations and removals have opposite characters. Open paths preserve the type, graph rotations preserve number, contractions remove opposite types and the regional average deletes changes of the wrong character. The unmarked occupied wedge is fixed by this operator, even when its vacuum component is zero. Gauge operations and testing the scalar are neutral. In particular $\mathcal T_s$ and $\mathcal N_s$ in Products are equivariant **as operations on the arrays**, with scalar extraction vanishing unless the total charge is zero modulo $m$.

For the inductive step in Columns take the span of columns of weights strictly below $w$, including the allowed profile derivatives. It is invariant by induction. Project onto this span along the kernel of the list through $w$ with $(w,0)$ removed. This projection is unique by triangularity, and its kernel is invariant by (3). For the remaining part of the averaged input, $P_w=P_w^0$ by (3). Its leading matrix intertwines the charge, as does the inverse. This proves equivariance of the new column, and taking coordinates of the projected part proves equivariance of all lower matrices. The same argument with the whole list gives equivariance of $\mathcal D_s(\mathcal P\mathcal D_s)^{-1}\mathcal P$ including at a change of start. This proves the assertion of Charge for arbitrary $m$ with the choice (4).

## 4. Derivatives and invariant tensors

Let $V$ be the direct sum of the positive weights. With $R_0=\mathbb C[p_1,\ldots,p_4]$ acting by total derivatives, there are homogeneous $G$-invariant representatives $U$ with
$$
         V=R_0\otimes U,\qquad
         U_w\simeq V_w/\sum_\mu\partial_\mu V_{w-1},\qquad
         H_U(z)=(1-z^2)^4 H_V(z).                                   \tag{5}
$$
Here $z$ counts half-units. Both series exclude the identity and can be refined by integer charge. To review the point requiring the invariant projection, filter by the minimum number of constituents. A nonlinear commutator in a total derivative raises this count and the associated graded derivative is the ordinary product derivative. Its four-variable Koszul complex on an ordered tensor with a spinor has no positive homology since the spinor jet module is free. The diagonal derivative action with a free factor stays free by triangular translation of that factor. On one ordered curvature factor $B$ the linear Bianchi identities identify its coordinate module with the syzygy in
$$
       0\to B\to R_0^4 \xrightarrow{p\cdot} R_0\to\mathbb C\to0
$$
with the corresponding weight shifts. Tensor over $\mathbb C$ with any other module with diagonal action. The two free middle terms shift every positive Koszul homology group by two, by the two connecting morphisms of Derivatives (4). Two curvature factors therefore shift past the length four of this complex. The one-factor curvature exception has no constant color invariant. Project onto the required symmetries and average the tensor powers over $G$. The resulting direct summands still have zero positive homology, including any summand with a symmetric invariant. At fixed total weight, counting each exterior generator of the Koszul complex as weight one, the filtration is finite. Lifting a closed element from the associated graded successively gives the same acyclicity for $V$. Choose complements by averaging an inner product over the signed spin action, $\iota$ and the formal circle as in (4). The induced free-module map is onto by induction in weight and its kernel $K$ has $K/(p)K=0$ by the degree-one homology calculation. A nonzero element of least homogeneous weight in $K$ would contradict that equality.

For example the first dimensions from (5) and [Jets section 3](jets.md#3-examples-and-cross-checks) are

| $G$ | $3$ | $7/2$ | $4$ | $9/2$ | $5$ |
|---|---:|---:|---:|---:|---:|
| $SU(r)$, $r\ge3$ | 6 | 24 | 61 | 104 | 192 |
| other simple types | 6 | 24 | 61 | 100 | 156 |

In the derivative-compatible prescription insert $(\partial^\gamma u,f)$ by $(u,(-1)^{|\gamma|}\partial^\gamma f)$ **before** identifying any arguments, in every term including all contacts. This uses (5) in physical coordinates. No linear relation among derivative presentations remains to be checked. The moved derivatives lower the weight budget by precisely their order and leave the charge and involution actions unchanged. The identity acts by its ordinary integral. For $p$ labels of maximum dimension $\Delta$ a bound through
$D+1+\lceil\Delta\rceil$ derivatives per argument suffices, with $D=\max(5,4+\lceil p\max(\Delta-4,0)\rceil)$ as in Products. A joint profile bound can use order $(D+5+\lceil\Delta\rceil)p+2$ by the Fourier argument of the limits proof.

## 5. Coincidences and changes of start

For clarity we describe the prescription and the estimates that survive the change in color. Use the first $r_w$ with $J_s\ge\lceil w\rceil$. For a set $I$ with $|I|\ge2$ take
$$
  w_I=4+\sum_{i\in I}(\Delta_i-4),\qquad
  r_I=\min\{s:J_s\ge\max(|I|,5,4+\lceil\sum_{i\in I}(\Delta_i-4)_+\rceil)\}.
$$
Here $(x)_+=\max(x,0)$. The reference for any subset is no larger. Use the full lift $\mathcal D_s$ on the common diagonal, with factors $\rho_s^{|\gamma|}$ on profile derivatives. Its coefficient matrix on averaging children is $\mathcal M_s$ of Columns (6). After factoring $R^{-w}(\rho_{s+1}/\rho_s)^{|\gamma|}$ out of **each column**, (1) and the triangular profile solution give the diagonal blocks $H_w$ up to $C_j R^{-9/10}$. The inverse factors are on the left. Put
$$
     \mathcal L_{s,i}=M_{i,s}^{-4}
          \mathcal M_{s-1}^{-1}\cdots\mathcal M_i^{-1}.
$$
The product order matters even within one charge. The singleton at $s\ge r_w$ is $a_{r_w}^4\mathcal D_s\mathcal L_{s,r_w}v$ on its profile, using the physical vector of section 1 at $(w,0)$. For a set $I$ of size at least two start at $T=N$ or $T=t<N$. Use the singletons and first construct all proper subsets. Put $Q_T=0$. With the linear step **summed** over children form
$$
\begin{aligned}
 A_s&=\mathcal T_sQ_{s+1}+[\mathcal N_s(G_{s+1})]_I, &
 z_s&=(\mathcal P\mathcal D_s)^{-1}\mathcal P A_s,&
 Q_s&=A_s-\mathcal D_s z_s ,\\
 v_{r_I}&=0,&
 v_{s+1}&=R^{-4}\mathcal M_s^{-1}(v_s-z_s),&
 G_s(I)&=Q_s+\mathcal D_s v_s .
\end{aligned}                                                       \tag{6}
$$
Run the first row down and the second up. Use the same transported coordinates at every child of one parent. If $w_I$ is below the minimum, omit the coefficient operations. Below the reference use the unsubtracted recursion. Summing the images of the child corrections restores exactly $\mathcal D_s(v_s-z_s)$, the term needed in (6). This also proves that at the start each additional field term is a single-root local stencil with profile derivatives of total order at most $w_I-w$. Align the placements and all inspection decisions as in Products, independently of absent labels. Equation (6) preserves charge by section 3 and induction on the number of labels.

The analytic bounds now follow from the scalar and array recursions of Columns and Products. We detail how their growth conditions enter. For a fixed test list of top weight $\bar w$ the inverse at a step costs at most a pre-ratio constant times $R^{\bar w-4}$. Any prescribed positive extra power pays the constant eventually, since the ratio thresholds include the finite lists through the current order and can require a power tending to zero. For a difference of starts the terminal step of comparison at $t-1$ uses separate estimates. At each earlier step the linear remainder has the additional full inverse power from zero readings, and the matrix difference uses the ordered identity $A^{-1}-B^{-1}=A^{-1}(B-A)B^{-1}$. The proof of Columns (8)–(10) gives
$$
 \|\mathcal L_{s,i}\|\le C_{\epsilon,I}M_{i,s}^{\bar w-4+\epsilon},
 \qquad
 \|\Delta\mathcal L_{s,i}\|\le C_{\epsilon,I}M_{i,s}^{\bar w-4+\epsilon}
           \omega_s,\qquad \omega_s=M_{s,t-1}^{-1/20}\quad(s<t).
$$
Here and below the undifferenced bound also holds up to its own start.

A connected increment on $q\ge2$ parts costs $p_s^{q-1}$ times their costs by One step and Products (7). It has the same support argument as a linear occurrence, with the additional hits joined before taking the anchor derivative. All powers of fixed local constants here, including $p_s$, cost $C_\eta M_{0,s}^{\eta}$ for each $\eta>0$ and each fixed list. This uses $x_s=x+B_g\log M_{0,s}$ with $B_g>0$, and the delays of Flow. The exponent from multiplying the parts is $\sum_b(w_{I_b}-4)=w_I-4$. The downward recurrence for $Q_s$ has a gain from Columns (3) after each zero-reading projection. The upward sum for $v_s$ is $-\sum_{r_I\le i<s}\mathcal L_{s,i}z_i$ on its ancestor chain. As in Products section 3 distribute $\epsilon$ among the proper subsets, the local constants and the inverse, leaving a positive power for the geometric sums. A difference uses just one changed term, with $\omega_{s+1}/\omega_s=R^{1/20}$ in the downward step. This proves the same bounds as Products (6) for $G_s,Q_s,z_s,v_s$ and the extracted scalar $W_s$, namely $C_{\epsilon,I}M_{0,s}^{w_I-4+\epsilon}$ and the same with $\omega_s$ in the difference. These estimates are uniform in the period, start and depth for fixed $I$.

Subtract the full singleton scalar. For an even list of at least two labels with $w_I\ge0$ subtract the Taylor polynomial through total order $w_I$ of the joint test at the central site on the short lift, as in Products (8). Use zero subtraction on failed lifts or negative budget. Other scalar terms vanish unless the charge is zero modulo $m$. The remainder on the lift gains $\rho_s^{w_I+1}$ with polynomial cover costs and on a failed lift uses spare exponential cover. For $w_I<0$ in even parity the cost already has at least one full power of decay after summing positions, up to $\epsilon$. Thus on fixed compact tests the change of the total remainder is bounded by $C_{I,B}M_{0,t-1}^{-1/20}$ as in Products (9). At the start exponentiate all subset terms with the indicated scalar subtractions in the graded source algebra. Each multi-label term vanishes if its closed supports have no common point. The partition signs and sublist compatibility follow from this one exponential without separate vacuum divisions.

Finally if the supports meet $b\ge2$ separated groups the traversal length of the cover is at least their separation times $b-1$. A joined ball has physical diameter at most $C b_s a_s$. Spare cover gives the bound $C\exp[-c(b-1)M_{0,s}^{19/20}]$ of Products (10) at large $s$ for fixed lists, with an extra $\omega_s$ on differences. The actual conditional read of the retained stencil has physical radius $O_I(b_t a_t)$ by the summed finite widths of Products (11), since all changed repair and clipping widths are included in the delays. The operator bound at fixed period before compensation is $\exp(C_I V_t)$ by the fixed-type clover bounds and the unit norm of each raw letter as in Products (12). These facts will allow reflection on the cut microscopic halves. They do not by themselves give the bound for arbitrarily many groups in a growing torus.
