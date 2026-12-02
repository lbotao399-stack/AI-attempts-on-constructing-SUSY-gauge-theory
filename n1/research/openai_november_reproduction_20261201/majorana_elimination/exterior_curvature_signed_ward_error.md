# Error of the exterior-curvature approximation in the two signed Ward determinants

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14, [Issue 107][issue], input [2884479e][input]. Use the [original linear plus cubic insertion, (5)](integrated_four_leaf_ward_source.md). Keep the interacting signed vacuum, full Wilson hopping and the original thermal seam. At a selected leaf the exterior curvature in the linear insertion is the staple-aligned leaf multiplied by the mean quaternion scalar. A leaf entirely in the exterior retains its original curvature. All four orientations at both currents enter.

Fix $0<b<77/100$. Take the original $\beta=4\log N$, $3\mid N$, and $-b/\beta\le m\le1/2592$ inside the bare cap. Put $a=\max(c_b/\beta,m)$ with $c_b>0$ sufficiently small as in the [angular clipping theorem](all_period_clipped_normalization.md). Work at $t=N/3$ and its two centered-difference neighbors. Take the two spatial profiles $N^{-3/2}$, or the fixed-probe sum when translation averaging the schedule. A fixed nonsymmetric schedule is retained at both ends in the two-profile definition; applying the exact mark replacement there recovers the original translation-invariant physical value. Source and sink use the bare dimensionless clover units in [the physical stencil][ward].

Let $P_{\rm ext},\widehat\delta_{\rm ext}$ denote the original numerator and denominator readings with just those exterior-curvature linear insertions at each end. The common positive signed partition is divided out once in each independent history. In a convention dividing each two-clover row by $g^2$, multiply both determinants and the bound by $g^{-4}$. For sufficiently large admitted $N$ there are constants $C_b,c>0$, independent of $N,m$, such that
$$
 |P-P_{\rm ext}|+|\widehat\delta-\widehat\delta_{\rm ext}|
 \le C_b a^{-1}\beta^{-5/2} e^{-2ca t}.                                 \tag{1}
$$
In the negative angular strip the right side is bounded by $C_b\beta^{-3/2}e^{-c' t/\beta}$. This is an absolute estimate. A signed lower margin in units of (1) is still required to transfer the endpoint sign.

## Original probability and the two source coefficients

On the event with no marked angular box the oriented Pfaffian is positive and $\operatorname{Re}D_m\ge\theta W+\eta a$ for constants $\theta,\eta>0$, where $W$ is the covariant Wilson half-Laplacian. For $m\ge c_b/\beta$ one can use $\operatorname{Re}D_m=W+m$. The [all-period angular proof][angular] bounds every fixed moment of each $\sqrt\beta$-scaled plaquette chord on the unmarked event, uniformly at translated sites. The [clipping comparison, proof of (1)](all_period_clipped_normalization.md) gives clipped mass of its complement at most $C e^{-c_b'\beta^2}$ in original signed partition units for threshold $c_b/\beta$. When $a=m>c_b/\beta$ the clipped weight at threshold $m$ is already the nonnegative physical Pfaffian; the exceptional probability obeys the same bound.

At each fixed root, the exterior-curvature coefficients have root-mean-square norm at most $C_b\beta^{-1/2}$ on the good event in these partition units. Indeed if $L\ge3$ the selected link's squared chord from its staple direction equals $2(1-x)\le (2/L)\sum_{p\ni e}(1-q_p)$; moving the actual link to that direction changes its incident fundamental loop by this chord in norm. The actual loop and its clover have the same $L^2$ bound from their plaquette defect. If $L<3$ one incident defect exceeds or equals $1/2$, so the bounded coefficients there cost $O(\beta^{-k})$ in squared mean for any fixed $k$ by the high plaquette moments. This argument works leaf by leaf, including unselected leaves. The local cubic coefficients have root-mean-square norm at most $C_b\beta^{-1}$. Formula (5) and its bounds give this pointwise for $L\ge3$, $x\ge0$; either contrary condition forces one of the same bounded number of large face defects. All coefficients are bounded on the exceptional angular-box event as well.

## Covariance on the spatial slices

On a good configuration conjugate $D_m$ by the exponential of $ca$ times a real site function with Lipschitz constant one. The change in its operator norm relative to the unweighted matrix is at most $8(e^{ca}-1)$ from the unit directed hops. Choose $c$ so this is at most $\eta a/2$. For $Q=\theta W+\eta a/2$ the weighted inverse therefore factors as $Q^{-1/2} B Q^{-1/2}$ with $\|B\|\le1$, by taking the real part of the correspondingly rescaled matrix. The onsite charge conversion is unitary. The diagonal entries of $Q^{-1}$ are uniformly bounded by the scalar heat-kernel majorant on the four-dimensional torus, as in the [angular proof](all_period_clipped_normalization.md). In particular every entry of the weighted propagator is an inner product between vectors of bounded norm, with one family indexed by its row and one by its column.

For the spatial slice at fixed time, write $S$ for its orthogonal projection. Semigroup domination in the spin and color norm follows by expanding the covariant heat kernel in lattice walks and taking absolute norms of its unitary transports. The scalar spatial sum of the torus Green kernel at equal time is
$$
 \frac1N\sum_{j\;\mathrm{temporal\ modes}}
  \frac1{\eta a/2+\theta[1-\cos(2\pi j/N)]}\le C_b a^{-1/2}.
$$
Here $j=0,\ldots,N-1$ labels periodic scalar Fourier modes after domination; the physical gluino still has its antiperiodic seam. The zero term costs $2/(N\eta a)$, and $N\sqrt a\ge1$ for sufficiently large periods. For the others use $1-\cos(2\pi j/N)\ge c\min(j,N-j)^2/N^2$ and integrate the decreasing reciprocal. The row-sum bound gives $\|S Q^{-1} S\|\le C_b a^{-1/2}$. A bounded number of neighboring slices costs only a constant by Cauchy–Schwarz on the positive form. The operator norm of the weighted propagator between two such slices is consequently at most $C_b a^{-1/2}$. Taking the site weight equal to the distance from the first of the two supports gives an additional factor $e^{-ca(t-O(1))}$ after undoing the conjugation. For individual spatial slices and translated site offsets the weight may simply depend on time and is constant on each slice.

## One and three cross contractions

A product of an odd insertion of degree one or three at each end has either one or three cross contractions on a good configuration. An internal contraction is a bounded matrix entry on its local support. With one cross contraction the entire spatially normalized sum is a matrix element between two coefficient vectors on the slices; its absolute value is bounded by their norms times $C_b a^{-1/2}e^{-ca t}$. The internal propagators may be included in the coefficient vectors. For each root displacement and each spin-color component only finitely many offsets occur, all uniformly bounded. Splitting into these fixed offset and component choices also handles the axis dependence of the schedule by setting the coefficient to zero when it is absent.

With three cross contractions each Wick summand has a kernel equal to the entrywise product of three matrices between the spatial root labels. Keep one cross propagator in the last slice operator norm and take the other two in their uniform inner-product factorization. Explicitly, if $H_{ij}=\langle u_i,v_j\rangle$ with both vector families bounded in norm by $C$, then $A_{ij}H_{ij}$ is the compression of $A\otimes I$ between the maps $e_i\mapsto e_i\otimes u_i$ and $e_j\mapsto e_j\otimes v_j$. Its norm is at most $C^2\|A\|$. Fixed spatial translations and exchanging the two endpoints in a skew contraction preserve these bounds. Thus three cross propagators also cost at most $C_b a^{-1/2}e^{-ca t}$, uniformly in spatial volume.

The expected squared norm of a source vector on a normalized spatial slice is the spatial average of its expected squared coefficients. Apply Cauchy–Schwarz to the source and sink norms. The contributions with linear/linear, linear/cubic and cubic/cubic insertions are bounded respectively by
$$
 C_b a^{-1/2}e^{-ca t}\beta^{-1},\qquad
 C_b a^{-1/2}e^{-ca t}\beta^{-3/2},\qquad
 C_b a^{-1/2}e^{-ca t}\beta^{-2}.                                       \tag{2}
$$
For the excluded angular boxes use the [all-field separated cofactor estimate, (2)](physical_clipped_source_locality.md) with its clipping threshold $4s=a$. The finite list of up to six local gluino rows has at least one cross pair, so each of its bounded gauge coefficients costs at most $C a^{-3}e^{-c a t}$ in clipped units. Direct summation on two normalized spatial slices costs $N^3$. Their product with $e^{-c_b'\beta^2}$ absorbs this spatial factor and any fixed power of $\beta$, since $\log N=\beta/4$. Decrease $c$ once to accommodate both estimates. This proves (2) in the original signed units after taking absolute cofactor bounds. Centered differences at the neighboring clocks preserve each bound.

The [original two-spin determinant formula](finite_thermal_negative_ward.md) is bilinear in the independently integrated columns. In each difference of products from (1), one column costs at most $C_b a^{-1/2}e^{-ca t}\beta^{-3/2}$ from (2), and the other costs at most $C_b a^{-1/2}e^{-ca t}\beta^{-1}$. Their product gives (1). The fixed negative endpoint $-1/2592$ eventually lies outside this angular strip; the exterior determinant and the critical trajectory there remain to be controlled.

## Every strict coefficient below the one-loop pole

The same comparison (1) holds for every fixed $0<b<b_{\rm pole}$, $-b/\beta\le m\le0$, on the compatible tori of the [strict subpole theorem][subpole]. Here $b_{\rm pole}$ is the full one-loop Wilson mass coefficient in stiffness units. Keep $a=c_b/\beta$, and take the donor's $\beta=4\log N/K$ with fixed $K>0$. A cube side between $\sqrt\beta$ and $2\sqrt\beta$ must divide $N$ with even quotient. The constants depend on the strict margin and $K$.

On a field with no marked box the donor bounds $W+\lambda D_0^*D_0$ below by $b_1/\beta$ for fixed $\lambda$ and $b_1>b$. Also this form always dominates $W$. For the original massive matrix $D_m$, set $R=I+\lambda D_m$. Expanding the square gives
$$
 \operatorname{Re}(R^*D_m)
   =(1+2\lambda m)W+\lambda D_0^*D_0 + (m+\lambda m^2)I
   \ \ge\theta W+(\eta/\beta)I .
$$
Indeed choose $\theta>0$ with $(1-2\theta)b_1>b$ and take $2\lambda |m|\le\theta$. A fraction $1-2\theta$ of the donor form pays $|m|$ with a fixed margin, leaving at least $\theta W$. Conjugate $D_m$ by the same exponential spatial or temporal weight of Lipschitz rate $c/\beta$, obtaining $D_w$. Set $R_w=I+\lambda D_w$. Boundedness of $D_m$ gives $\|R_w^*D_w-R^*D_m\|\le C_\lambda c/\beta$, by comparing the two products directly. Choose $c$ to retain half of the margin. The weighted covariance now factors as
$$
 D_w^{-1}=(R_w^*D_w)^{-1}R_w^* .
$$
The positive real-part bound makes the square product invertible. The first factor has the same $Q^{-1/2} B Q^{-1/2}$ representation as above, and $R_w^*$ is a sum of bounded nearest-neighbor terms. Thus the individual-entry factorization and the $C_b\sqrt\beta$ spatial-slice bound survive, with at most one extra slice on the source side. This does not require positive real part of $D_m$ itself on this larger interval.

The strict subpole theorem controls the entire exceptional clipped weight by $C_b e^{-c_b'\beta^2}Z_m$, taking $c_b$ sufficiently small. Its positive lifted densities at all spin seams have ratios $1+O(e^{-c_b'\beta^2})$ and agree with the original positive Pfaffian on the common good event. The [single-face transfer bound][angular] on the all-antiperiodic closure therefore supplies the same good-event plaquette moments at the physical seam: removing the exceptional event from the signed exponential costs at most $e^\beta C_b e^{-c_b'\beta^2}$ in partition units. This gives the two root-mean-square bounds used in (2). The rest of (1) follows with the same angular and radial source insertion (5). In particular for every such strict $b$, the complete physical-clock sign equals the exterior-curvature sign whenever the latter has magnitude greater than the right side of (1), separately for each determinant. No such lower bound on the critical trajectory is used here.

[Slice, Wick and exponent checks](check_exterior_curvature_signed_ward_error.py).

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[angular]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md#the-complete-fine-law-on-the-angular-good-event
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage30_20261124/wilson/ward/current_and_ward.md

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2884479e96bbbca2c66eced24fe7853116d2fd2a
[subpole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md
