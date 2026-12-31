# Computing the marked columns again

Use the common trial family and the fitted solution of [feedback](feedback.md).
Keep the vacuum parameters fixed while extracting external coefficients.
The following construction specifies **which** inverse, profiles,
coincident counterterms and scalar to use with [the new reference](reference.md).
It also covers the restricted charged comparison in C16. The hypotheses on
the underlying gauge and stopped heat integrals remain those of the cited
source estimates.

## 1. One law and three types of letters

Use the $24$ oriented current stencils of weight $w=7/2$ and the six
color-contracted bilinears of weight $w=3$ with their original signs and
normalizations in [Insertions §2](../overlap_adjoint_20261205/overlap_division_insertions_dec24.md).
Give each external source a separate label. The ordered coefficients
can be computed first with square-zero labels and then by polarization.
An odd label stands on the left of its odd operator. The total factor
is even. Multiplication uses disjoint label sets with the induced signs.
A source in the regular part increments the exponent. In the exceptional
part it increments the packing entry with its assigned set, leaving the
coverage and off-set tests in force.

In the ordered Wick calculation the lists, from left to right, are

1. any **raw** source letters still to be applied at this birth,
   with their true arguments, including a contribution prescribed as
   a contact scalar,
2. the incoming exterior letters with arguments $1-P_1$ or $P_1$,
3. the signed comparison changes of [reference (4)](reference.md).

All contraction and open kernels of the rectangular calculation use the
same $P_0,B_0,S_z,H$ of the table. No $P_0$ is inserted as an incoming
projection. Reduce the raw canonical list and the change list separately
as in Rotation §4. Repeated coordinates join the records even if their
algebraic term becomes a scalar. The external-word anticommutators
and the physical centering contacts are separate operations. The
physical source is formed before the canonical reduction.

In each reduced list the type, site, spin and color coordinate occurs
at most once. For mixed contractions retain the order of the lists.
Within an antisymmetrized list average over the two orders of each pair.
The send rule of [assembly §3](assembly.md) includes the list number in
the target. Passing from two to three lists increases the row and column
bounds for sends by at most a fixed factor after taking the maximum over
the indicated argument types. The bound for an open argument is
unchanged up to a fixed stencil constant. Thus the same $h$ choice,
made for these finitely many types, gives the two gains there. A raw
stencil at a marked birth is paid by its prescribed stencil norm.
The costs in the exceptional product are independent of the number
of external labels except for their own slots and the original
submultiplicative coefficient norm. In particular there is no
additional comparison exponential per external label.

This proves the parts of [Local §§1–2](../overlap_adjoint_20261205/overlap_division_local_dec24.md) and
[Spin Gaussian §7](../overlap_adjoint_20261205/overlap_spin_gaussian_dec25.md) that use the compatible
reference. The support and seed estimates apply to these lists on
the same Gaussian marginal, including shared endpoint and ordering
tests. Every extra occurrence pays its own coefficient. For instance
the part containing a prescribed label is bounded by assigning it
to one factor and summing the unrestricted positive majorants of the
others. All these operations commute with restriction to a sublist.

## 2. The isolated occurrence and the inverse

For a direction at a specified child root write $T_s G,u_s(G)$ for the
increment and its extracted scalar, using the corrected linear
calculation. No preimage count occurs yet. One may take a small
nilpotent radius and divide it out by linearity. Use the **same**
covers, common balls and indicator corrections for each basis direction
at a given support. In particular the resulting $P_w$ is the reading
of a definite linear placement.

A nonprincipal occurrence has a second small factor, an incident seed,
a cut path, or a companion with its hard tail. The estimate in assembly
can pay any fixed extra power of $L$ on these errors by taking the original
delay at fixed $L,h$. The large input covers use their $e^{-c n}$
reserve for $n^3\ge L$. On the remaining short singleton, all arguments
of the differentiated sheet are on the identity branch of the clipping.
No comparison occurs. After removing the cut tails, the open rows,
their first differences and the response to a gauge direction are
therefore exactly the ones estimated in
[Linear §§2–4](../overlap_adjoint_20261205/overlap_division_linear_dec24.md). In particular the flat end
costs $CL^{-3/2}$, a first difference costs one additional $L^{-1}$,
and the constant, affine and remaining parts of the gauge direction
cost $C/L,C/L^2,C/L^3$. A color singlet has no invariant one-adjoint
value. Its gauge gradient kills the pure-gauge part. This leaves
$L^{-3/2} L^{-2}$ for the current, and two $L^{-3/2}$ ends for the
bilinear. The zero-reading gain in Linear (1) uses the same flat
transport and first-difference cancellations before the absolute
sum. The short lift and alignment are independent of coefficient
values. Changing a mask retains its signed old-domain difference with
a deciding flag. Hence, with $H_\tau=t'/t$ in odd parity and $1$ in
even parity, the three inequalities of Linear (1) hold,

$$
\begin{aligned}
 \|T_sG\|_A+|u_s(G)|&\le C_A L^{-w}\|G\|,\\
 \|T_sG\|_A+|u_s(G)|&\le C_A L^{-w-1}\|G\|\quad(P_wG=0),\\
 \|L^w P_w T_sG-H_\tau P_wG\|&\le C_A L^{-1}\|G\| .
\end{aligned}                                                        \tag{1}
$$

The first and third use the raw fixed stencils at the first step.
For a fully varied input test the zero **constant** reading instead
gives $L^{-\nu}$ extra with $\nu=9/10$, by
[Tests §2](../overlap_adjoint_20261205/overlap_division_tests_dec24.md). This uses the displacement in
the child cell and the spare cover for the profile variation. The
coefficients of (1) include the exceptional increments. The scalar
vanishes in odd parity.

Initialize $U_N^o$ by the raw stencil columns. Define, at the parent $o$,

$$
 B_s^o=L^{-4}\sum_{u\mapsto o}T_s U_{s+1}^u,\qquad
 M_s=P_w B_s^o,\qquad U_s^o=B_s^o M_s^{-1}.                           \tag{2}
$$

Children have the common lifted spin convention of
[Inverse §1](../overlap_adjoint_20261205/overlap_division_inverse_dec24.md). Translation covariance of the
actual rule gives independence of the root for $M_s$. This uses the
sum over the actual offsets. There is no assumption of equality of
individual offsets. Split an input into its fixed compact realization
of $P_w G$ and a zero-reading term. The first two inequalities of (1)
then give the bracket $\|P_wG\|+L^{-1}\|G\|$ in place of $\|G\|$
up to a constant. If the column bound was $K$, it follows that

$$
 \|L^wM_s-H_\tau I\|\le C_A K/L,\qquad
 \|L^w B_s^o\|_A\le C_A(1+K/L).
$$

Take $K$ greater than the raw bound and $8 C_A$, then $L$ with the
first error at most $1/4$, $K/L\le1$, and $2\le L^{1/100}$.
Since $3/4\le H_\tau\le5/4$, the lower singular value is at least
$L^{-w}/2$. Thus $P_w U_s^o=1$, $\|U_s^o\|_A\le K$ and
$\|M_s^{-1}\|\le2L^w\le L^{w+1/100}$. This proves invertibility
on every trial, including complex trials in the specified disks.
These are fresh matrices, computed on this entire unmarked history.

## 3. All degrees in physical units

Use the ordered product $C_{s,t}=M_{s-1}^{-1}\cdots M_t^{-1}$.
For one test, or two tests on the original common site, form $D_N$
by multiplying the bare stencil at that site by the test or product.
Set $D_s^o=L^{-4}\sum_{u\mapsto o}T_s D_{s+1}^u M_s^{-1}$.
It agrees with $U_s^o$ on constants and $P_w^{\rm c}D_s^o=1$.
The varied profile terms cost at most $C_A L^{-\nu+1/100}$
times the previous norm by Tests (4)–(5), so the column is bounded.
The inverse of (2) is used at *every* occurrence of this formula.

Use the norm of [Connected (1)](../overlap_adjoint_20261205/overlap_division_connected_dec24.md) including
the root, the six regular derivatives, exceptional values, the slot
moment and cover exponent two. Reserve the larger exponents there.
Summing (1) over children costs $C L^{4-w}$. To pass to the nonlinear
bound, a hit at cover $n$ can choose at most
$C(1+b)^4(1+n)^4$ roots. Use one cover reserve. Enlarge every marked
hit by a common factor until the tree ratio in assembly §4 is small
on each of the two connected sums and the restoration. Reading its
degree-$k$ coefficient then costs at most $p_s^{k-1}$ times the
product of the $k$ marked bounds, as in Connected (3). In particular
the nonlinear update and its scalar together cost at most $p_s D^2$
when $p_s D\le1/2$, increasing $p_s$ once to contain the geometric
sum. Here $p_s\le P L^{s/100}$, since its losses are only fixed
powers of $1+b_{s+1}+S_{x_{s+1}}$. The leading linear constant was
fixed before $L$.

Give the labels shares $q_j$ of sum at most one, and radii
$r q_j L^{\alpha s}$ with $\alpha=2/5$. Put $\gamma=1/25$.
For the single transport $J_s^o=a_s^4 D_s^o C_{s,0}v_0$ the child
sum gives exactly $J_s$ by (2) and $a_{s+1}^4=a_s^4 L^{-4}$.
Its moving norm costs $C r L^{-9s/100}$, since
$4-w-1/100-\alpha\ge9/100$. Use the physical conversions of
Inverse (6)–(7) including the gauge and slot normalizations.

In external degree two form $A_s=\mathcal T_s Q_{s+1}
+[\mathcal N_s(J_{s+1})]_2$, $Q_N=0$. Here $\mathcal T_s$ denotes
the summed linear operation, $\mathcal N_s$ its nonlinear remainder.
At each root set $z_s=P_3^{\rm c}(A_s)_{\rm even}$ and
$Q_s=A_s-D_s z_s$, using both profiles and the full six coordinates.
For odd parity $z_s=0$. The even factor is bounded by
$CL^{1-\nu-2\alpha}=CL^{-7/10}$, the odd by $CL^{-3/10}$.
The nonlinear forcing has exponent $2(9/100)-1/100=17/100$.
It follows by induction that the two outputs cost at most
$K_2r^2 L^{-2\gamma s}$.

Restore the microscopic preimage by taking $v_0^{o_0}=0$ in this
degree and $v_{s+1}^u=L^{-4}M_s^{-1}(v_s^o-z_s^o)$.
Use the even $M_s$ of (2). Substitution gives
$H_s=Q_s+D_s v_s=\mathcal T_s H_{s+1}+[\mathcal N_s(J_{s+1})]_2$.
The preimage step costs $L^{-99/100+2\alpha}=L^{-19/100}$.
Omitted ancestors at distances at least $l$ therefore cost at most
$K_2r^2 L^{-2\gamma s}L^{-11l/100}/(1-L^{-11/100})$.
This is the exact ordered prescription of
[Collision (4)–(9)](../overlap_adjoint_20261205/overlap_division_collision_dec24.md), with one exterior
ordering sign and a product at the same original site. It vanishes
for disjoint profiles.

For the remainder of external degree at least three, $R_N=0$ in
the bare exponent. The bound is
$CL^{-1/5}|R_{s+1}|+P K^2r^2L^{-7s/100}$.
Choosing $L$ then $r$ as in Collision (11) gives
$|R_s|\le K_R r^2 L^{-\gamma s}$ and
$|G_s|=|J_s+H_s+R_s|\le Kr L^{-\gamma s}$.
Indeed $p_s |G_{s+1}|\le P K r L^{-\gamma}L^{-3s/100}$.
Thus the nonlinear smallness condition is simultaneous in depth
and external degree.

Use the extracted scalar from this **whole** input. Remove the full
linear identity insertion and, for degree at least two, the total
Taylor orders through three on the common lift of
[Scalar (1)–(4)](../overlap_adjoint_20261205/overlap_division_scalar_dec24.md). Its error costs
$C(1+k)^4(1+n)^4 L^{-36s/10}$ times the scalar norm. Use half radii
and the spare cover to pay the two polynomials, including the large
supports with no common short lift as in Scalar §3. On a fixed
physical box the position count costs $O_B(L^{4s})$. Dropping
the moving weights in at least two labels yields the exponent
$4-36/10-4/5-1/25=-11/25$. The summable physical bounds are
therefore exactly the four rows of
[Continuation (2)](../overlap_adjoint_20261205/overlap_division_continuation_dec25.md), with a tail
$L^{-p j}/(1-L^{-p})$ from level $j$ at each exponent $p>0$.
These bounds are for the integrated local arrays. A normalized
physical estimate requires the separate vacuum argument.

## 4. The restricted charged column and the two-variable refit

This is the mass calibration within C16, including (6)–(7) of
[Fitted calibration](../overlap_adjoint_20261205/overlap_fitted_calibration_dec25.md). Work on a small
closed disk of target shifts $\lambda$ inside the larger domain of
[feedback §4](feedback.md). All inverse products at a given $\lambda$
are from (2) on that **same** massless history. At real $\lambda$ the
two signed mass coordinates are interchanged by the reflected
conjugation in [Charged scalar §1](../overlap_adjoint_20261205/overlap_charged_scalar_dec25.md). Use its
paired supports and lift convention. The covariance in reference §2
commutes with this pairing. Hence the charge block is real with equal
diagonals and equal off-diagonals. Its eigenline $v=(1,1)^T$ persists
by analytic continuation. The eigenvalues of $L^3M_s$ on the real
line are in $[3/4,5/4]$. Put $C_{N,0}v=c_{N,0}v$ and
$b_N(\lambda)=a_0 L^{-4N}c_{N,0}$. From (2) we have

$$
 0<|b_N(\lambda)|\le a_0 L^{-99N/100},\qquad
 b_N(0)/a_N\ge 2^{-N}.                                               \tag{3}
$$

Indeed $\|M_s\|\le2L^{-3}$ on this block, so the product $C_{N,0}^{-1}$
has norm bounded by $(2L^{-3})^N$. This argument only uses invertibility
on the complex disk and positivity on the real interval. There is no
ratio of inverse products at different target shifts.

Use $m=b_N(\lambda)u$. In the centered variables of
[Charged action](../overlap_adjoint_20261205/overlap_charged_action_dec25.md) a mass mark is exactly
$h^2 b_N v$ at a bare site, since
$a_N^4 C_{N,0}h^2a_0^{-3}v=h^2 b_Nv$. Use the physical conversion of
that note, including its argument order, external rescalings and pair
contacts. Introduce no bare nonlinear mass insertion. In the moving
norm give this label exponent $7/10$. Its single contribution is
$a_s^4D_s^o C_{s,0}h^2a_0^{-3}v$ and costs $C_m rL^{-29s/100}$.
Charge forbids a scalar at first order. Every higher term with at
least one mass label gains at least $L^{-7/10-2/5}$ in the radii.
Including the largest child-summed linear factor $CL$, its remainder
$Y$ and the additional extracted scalar are bounded by

$$
 C L^{-1/10}|Y_{s+1}|+P(K')^2r^2 L^{-7s/100}
 \le K'_2r^2 L^{-\gamma s} .
$$

Take $CL^{-1/10-\gamma}\le1/2$, then $K'>K+C_m$,
$K'_2\ge2P(K')^2$, and decrease $r$ to satisfy the smallness
requirements of [Ball (2)](../overlap_adjoint_20261205/overlap_charged_ball_dec25.md). The first
term with $Y_N$ vanishes. The estimate also follows for the mass
alone. With $l$ identical copies of weight $1/l$ the $k$-subset
factor tends to $1/k!$. The degree tail at half radii is at most
$2^{-k}$ times the majorant. This justifies ordinary mass
coefficients with the original finite source identity.

Now add $z$ to the **last** wave only, within the disk of feedback §2.
There is no return from this varied last step. Its unprojected linear
and nonlinear bounds are $C_{L,h,x}|G_1|$ and
$p_0 |G_1|^2/(1-p_0 |G_1|)$ after enlargement by a fixed factor.
The wave increment of the graph has the bound of feedback (1), and
every changed kernel is controlled by reference §3 on the common
disk. This verifies the final-step use in
[Refit §1](../overlap_adjoint_20261205/overlap_charged_refit_dec25.md).

Take the scalar Hessian reading of the whole occupied line minus
$x_*$, and the opposite-type two-leg wave reading of the complete
local logarithm. They are bounded on a fixed smaller polydisk by
the anchored second-derivative estimate per unit volume and
the normalized two-leg estimates. The identity-chart line is
nonzero by its exponential representation. The scalar extraction
drops out of its Hessian. The same estimates bound the signed mass
reading $f=\mu_0/a_0$. Charge makes the first two residuals even in
$u$ and $f$ odd. At $z=u=0$ the residuals are $(\lambda,0)$. Their
$(\lambda,z)$ Jacobian at zero is triangular with diagonal
$1,\partial_z F_f$, where $|1+\partial_z F_f|\le3/16$. Thus the
inverse and the second derivatives are uniformly bounded on the
required smaller domains. With $K$ enlarged as in Refit §2 the
fixed inverse iteration has derivative at most $2K^2\rho\le1/2$
and displacement at zero at most $K^2|u|^2$. It gives an even
holomorphic solution with $\|(\lambda,z)\|\le2K^2|u|^2$.

On this solution $f'(0)$ is unchanged from the single column.
The short signed reading is one by $P_3^{\rm c}D_0=1$. The
physical full reading differs at linear order by at most
$C(|p|+e^{-A m_L})$ by the slot moment and the long-support
reserve in Charged scalar (4). Here use the sixteen signed
momenta of [AP Ward §4](../overlap_adjoint_20261205/overlap_ap_ward_dec25.md) with $|p|=2\pi/n_0$.
In particular $3/4\le f'(0)\le5/4$. The uniform analytic bound
then gives $1/2\le|f(u)/u|\le3/2$ on a fixed smaller disk. The
physical coefficient retains the higher-degree contractions of
Charged scalar (5).

Finally use the *physical*, two-integration bounds
$\eta,M$ of Fitted calibration §§2–4, separately at both distances
and at each $(i,N)$. Those integrals have not changed. The
two-sided bare response of feedback §4 gives the same sublevel
pullback. The AP Ward numerator vanishes identically along the
zero-mass coupling line. Thus for $H=\mathfrak m/a_N$ one has
$|H'(0)|\ge2^{-N}\eta/M$ by (3), with no coupling derivative term.
Take the uniform refit disk $R$ smaller as in Fitted calibration §5,
then $R_1=\min(R/2,R\eta^2/(4M))$ and
$R_2=\min(R_1/2,2^{-N}a_N\eta^3 R_1^2/(8M^2))$.
The same shifted entire bounds give
$|H(u)-H'(0)u|\le4M |u|^2/(a_N\eta^2 R_1^2)$ on $R_2$.
It follows there, with analytic values at zero, that

$$
 H=2f\,\frac{H/u}{2 f/u},\qquad
 \frac{2^{-N}\eta}{6M}\le\left|\frac{H/u}{2 f/u}\right|
                  \le\frac{3|H'(0)|}{2}.
$$

This is the original half-overlap comparison on the reassembled family.
Its final Ward radius is permitted to depend on cutoff and period.
The argument does not use a uniform lower bound for the unscaled
Ward slope.
