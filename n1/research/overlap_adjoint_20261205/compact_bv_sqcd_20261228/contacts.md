# Locality in the transport roots and the value of the three-hit scalar

This is a result for the **interacting trajectory**, conditional on the original estimates. It gives an unscaled contact subtraction at every width and a separate asymptotic for its leading part. The latter cannot stand in for the former. It also gives an explicit fixed-source obstruction to discarding the term.

## 1. Domain and statements

Keep exactly the original law, hypotheses and common schedule in [shared paths section 1](shared_paths.md#1-scope-and-inputs). In particular the group is $SU(2)$, the period $d$ and retained level $t$ are fixed first, $a=a_N$, $y=x_N$, $\beta_N\asymp y$ and $\log(1/a)=O_d(y)$. Use the following inputs on this same law at `ca2446dc`.

* [Triple (1)–(5)](../overlap_ward_contact_triple_dec28.md), blob `dda31d028e02d17063eff537620e3fdbbe68ce2a`. Use its signed coefficient (2) with the same order, both link placements, multiplier and mask. Write $\mathcal T_j$ for the contribution with three specified hits, of which $j$ are ordinary and $3-j$ corrected equations. Equations are in the combined correction, and the birth noise is never hit. The term in the gauge equation has the opposite sign.
* [Complement (1)–(2)](../overlap_ward_contact_measure_dec28.md), `cd905825f69e26e4fb99b9ab1ba9c2c936f52f3b`, and [Table (1)](../overlap_joint_schedule_table_dec26.md), `e740066ac9bbe1c41b68ec70286c9397fefc5486`. Keep any of those full elementary complementary coefficients, including the output and the allowed independent even clover sums $Y$. In this note $\|\cdot\|_{\rm var}$ integrates the output Hilbert norm in the original vacuum units **before** averaging the history. One can still apply arbitrary bounded Borel readings of that history and output. All coefficient products use the same history.
* [Variation (1)](../overlap_joint_schedule_variation_dec26.md), `12bdbf486f0432f8c14c37b4f4e2107536bf0b27`, and [Passage section 3](../overlap_joint_schedule_passage_dec26.md), `38643b7d3b4d7afff33f193983795526fad3569c`. A box of polynomial side in $y$ has all its plaquettes within $\tau(y)\le C S_N/\sqrt y$ of identity except on an event of $|\rho_t|$ mass at most $C y^C e^{-S_N^{3/2}}$, by the single flag estimate and the union bound. Here $S_N=\exp((\log\log y)^2)$ and $d|\rho_t|=\|T\|d\mu/\mathcal Z$ for the unmarked retained output $T$. Use simultaneity of gauge rotations of the history and invariance of this positive measure as in [Elementary section 1](../overlap_spectrum_contacts_dec25.md).

For the three hit rows themselves first use all of [Profiles (2)](../overlap_division_profiles_dec24.md), `4944a3e51a6941f607060b420a0d189d982d270e`. Put
$$
 v_i(u)=\sum_{h,X} w_{i,h,X}h^{-2}{\bf1}_{u\in B_{h,X}}
                 R_{i,h,X}(u)^T f_{i,h,X}(u),\qquad
 \sum_{h,X}|w_{i,h,X}|^2\le1,\quad |f_{i,h,X}(u)|\le1 .
$$
Here $h$ is the side in bonds of the prescribed cell with root $X$. Sides are ternary and the cell paths are deterministic, coordinate-monotone in their lift, including the descending tree. Include spin cuts. In the three shifts the columns after removing the slot units are $C^{-1}v_i$. Allow the additional types of Table as in section 4 below. The latter are not required for the lower bound. The complement always stays on the stated domain of Complement. We do not assume a new complementary estimate for arbitrary paths.

Write $c_{N,j}=-(Z_N g_0^2/(4h_N t_N))a^{j-3/2}$, so $|c_{N,j}|\asymp a^{j-2}y^{-1/2}$ in the nonzero current normalization of [Modulus (3)](../overlap_absolute_modulus_dec27.md). The following conclusions are uniform on the deterministic unit budgets.

1. In a smooth **joint multiplier** of the positions of the three hits and their three transport roots, take the Taylor polynomial at the one physical point $ao$ of the distinguished spinor in Triple (2). Use degree one for $j=0$, degree zero for $j=1$, and zero polynomial for $j\ge2$. Keep the original bounded site data, actual paths, gauge kernel and rough mask in the coefficients. The error in $\mathcal T_j$ is at most $C y^{-1/2}$ in variation for bounded derivatives through order two. The coefficients of physical degree $q$ used here have bounds $C a^{j-2+q}y^{-1/2}$. Thus this is locality also in the **roots**, which can be much farther apart than the differentiated kernel endpoints.
2. For $j=0,1$, in the term or the Taylor prescription keep only rows of sides $h<H_j$ and a finite stencil for the derivative supported within $C_P y$ bonds of $o$, where
$$
             H_j=a^{-1+j/2}y^{-\kappa},\qquad 0<\kappa<1/4 .                  \tag{1}
$$
The discarded contribution is at most $C y^{-1/2+2\kappa}+C_P a^P$ for any fixed $P>0$. For $j=0$ the remaining physical radius is $O(y^{-\kappa})$, and for $j=1$ it is $O(\sqrt a\,y^{-\kappa})$. All gauge dependence **introduced by these three legs and their kernel** then lies in that radius. Multipliers or observations brought from outside, including the prescribed mask and complement, retain their own dependence. The additional elementary types may all be dropped from these three hits with error $O(y^{-1/2+o(1)})$.
3. In $\mathcal T_j/c_{N,j}$ one can replace the kernel by the flat infinite one and take the three inputs directly from their roots to $o$ on prescribed short coordinate paths, leaving the three root frames intact. The signed comparison, including the full complement, has error $O(y^{-1/2+o(1)})$ in variation. At a common root the transport cancels up to the prescribed spin signs. For fixed square-summable physical tree data restricted to the available widths the scaled term goes to zero, but there is no uniform vanishing on the unit ball. In fact the unscaled term can diverge even on a **single fixed triple** of such data.

The jet assertion concerns deterministic functions of the displayed positions, uniformly smooth also when depending on fixed parameters. There is no derivative of any site profile or of a Borel test. Width sums with distinct tests on the summands are allowed in the estimates below for deterministic bounded coefficients of the stated sizes. After the estimate one can also take summable superpositions with the associated norm cost. A new arbitrary link-dependent choice of coefficients **inside** the deterministic width budgets is not assumed.


## 2. A root estimate using the positive output norm

At fixed sites $u_i=o,o+l,o+m$ in any assignment, write $d_i(X)$ for the distance in bonds from $u_i$ to $X$ in the cell lift. It is enough to use the sum norm, so $d_i(X)\le4h$. For a single row, temporarily suppressing $i$, put
$$
 \begin{aligned}
 E_X(u)&=\sum_{h} |w_{h,X}|h^{-2}{\bf1}_{u\in B_{h,X}},\\
 D_r(u)&=\left(\sum_X (1+d(X))^{2r}E_X(u)^2\right)^{1/2}.
 \end{aligned}
$$
The displacement is unique on any occupied pair since widths are at most $n/32$ in the periodic side $n$. A bounded number of paths per cell may be handled by linearity. Uniformly,
$$
       \|D_0\|_2\le C,\qquad
       \|D_r\|_\infty\le C\quad(0\le r\le2),\qquad
       \|D_{0,h\ge H}\|_\infty\le C H^{-2}.                                  \tag{2}
$$
Indeed the first square sums at each fixed $X$ using
$$
 h^{-2}k^{-2}|B_{h,X}\cap B_{k,X}|
                            \le(\min(h,k)/\max(h,k))^2.
$$
This matrix has bounded row sums on the ternary sides. For the second bound use Cauchy–Schwarz in $h$ at each $X$. The squared coefficient sum is at most
$(1+d(X))^{2r}\sum_{h\ge\max(1,d(X)/4)}h^{-4}\le C$. Now sum the squared budgets over $X$. Imposing $h\ge H$ instead for $r=0$ gives the third bound. The use of **distance** here avoids a spurious square root of the number of widths for $r=2$.

Consider one trilinear contraction $L$ at the three specified sites. The link kernel is covariant at the three sites, including the rotation of the tangent index at $o$. The deterministic coefficient on a summand can depend jointly on the three widths and roots, with bound $K\prod_i(1+d_i(X_i))^{r_i}$. Include in $K$ an upper bound on the kernel norm. We also allow factors depending on the links that transform covariantly into the same three root indices, with that same pointwise bound. For each positive integer $q$,
$$
       \left(\int |L|^{2q}\,d|\rho_t|\right)^{1/(2q)}
                          \le C_{q,t,d} K\prod_i D_{i,r_i}(u_i).              \tag{3}
$$
An extra bounded multiplier common to the whole sum is harmless. On an invariant event the same estimate holds with its $|\rho_t|$ mass to the power $1/(2q)$ in place of the total mass factor.

To see this, insert independent Haar gauge rotations at **all distinct original sites**, extending the action to the sampled history. Gauge covariance cancels each site action against its paired endpoint including a zero-length transport at a root. Each term then has exactly one adjoint matrix per root occurrence on the fixed data, with all other factors evaluated before this rotation. The tensor still has this description if one root equals another term's differentiated link endpoint. Expand the even power. Each distinct root occurring just once gives zero, by zero adjoint mean. Bound every surviving integral by the product of the norms and sum by partitions of the $6q$ positions into equal-root blocks of sizes at least two. First sum widths in each occurrence at fixed root. For a block of size $b\ge2$ the unrestricted sum over that root is bounded by the product of the counting $\ell^b$ norms of the corresponding envelopes, hence by the product of their $\ell^2$ norms. Dropping distinctness between blocks increases this nonnegative estimate. There are only finitely many partitions. This proves (3) including its assertion for an invariant event. No root independence of the original gauge or fermion law was used.

For the actual complement use its [estimate (1)](../overlap_ward_contact_measure_dec28.md) once. The error on replacing the complement by $Y[Z_{\rm c}]_I T$ for an **estimate** costs
$$
              C_{I,t,d} a^{1/100}\sup_{\rm histories}|L|.                    \tag{4}
$$
Here $[Z_{\rm c}]_I$ is the exact scalar coefficient on the complement. The product $Y[Z_{\rm c}]_I$ has bounded $L^p(|\rho_t|)$ norm for each fixed finite $p$ by Complement (2), Table (1) and Hölder. Thus (3) applies at each triple of sites before summing over $o$. For (4) use the deterministic version of (2) with the sum over $X$ **outside** the square. More precisely for $r=0$ the counting norm is at most $C\sqrt{1+y}$ by the triangle inequality over sides, disjointness at each side and Cauchy–Schwarz. At one site the weighted supremum for $r\le2$ is at most $C\sqrt{1+y}$ by disjointness and $1+d\le5h$. The high-side supremum for $r=0$ is still $C H^{-2}$ by summing $h^{-4}$. These polynomial losses are harmless against $a^{1/100}$. This use of (4) will always be made **with the cancellation or width powers of the error being bounded**. In particular it never discards the unscaled complement at cost $a^{-2+1/100}$.

For $r_i=0$ or for just one $r_i$ in $[0,2]$ sum over $o$ using the supremum on the designated factor and counting Cauchy–Schwarz on the other two translated factors. This costs $C K$ including (4). For a width tail with all $r_i=0$ take the supremum on the tail, gaining $H^{-2}$. Arbitrary restrictions on the other two width sums are permitted. All these statements hold also on restricting the assignment by deterministic positions, with the same bounds.


## 3. Unscaled locality

Start from Triple (2) with a fixed assignment. Both placements of the derivative have a bound $C e^{-c(|l|+|m|)}$ by Triple (3). If $j=0,1$ write $r=2-j$. The Taylor remainder of the joint multiplier on the chosen lift is at most
$$
           C a^r\left((1+|l|+|m|)^r+
                                    \sum_i(1+d_i(X_i))^r\right).              \tag{5}
$$
One may partition the deterministic summands according to the largest term on the right. Apply (2)–(4) with the one charged factor and then sum the offsets. For the first term no root is charged. The cost after the signed prefactor is $C a^{j-2+r}y^{-1/2}$. This gives the stated vanishing, including the case $j\ge2$ with the whole bounded multiplier and $r=0$. A coefficient of degree $q$ has the same bound with $q$ in place of $r$. The calculation uses the actual fine positions for both the source columns and the spin-frame signs. Taylor expansion is applied only to the external multiplier. For a periodic test one can lift the straight interpolation. For a spin test include the transition signs in the prescribed lift.

For the tail removal in (1), telescope the three high-side restrictions one at a time. On the bounded multiplier or its Taylor polynomial, each such tail gains $H_j^{-2}$ by section 2. The polynomial is bounded uniformly since the physical diameter at fixed period is bounded. Thus the lost part is at most $C y^{-1/2+2\kappa}$. This works even when the other two columns have a large fraction of their norm at one microscopic site. Cutting **all three sides together only if all are large** would not suffice for locality.

Here is a direct finite-stencil choice. On the original supported band of [regulator (3)](regulator.md) set
$$
          B=1-H^2/256,\qquad
          \operatorname{sign}H=\frac H{16}\sum_{n\ge0}
                       4^{-n}{2n\choose n}B^n,\qquad \|B\|\le1-1/512.         \tag{6}
$$
Truncate after $n=L$, differentiate the polynomial at the two links and use the original adjoint transport of the inward derivative. The $n$th differentiated block has norm at most $C(1+n)(1-1/512)^{n-1}$ by the product rule. Its reachable pairs of endpoints cost at most $C(1+n)^8$ since at least one hop is at a designated link. Both endpoints and all its used links are within $C(1+n)$ of $o$. This estimate retains all cancellations within powers of $B$. Section 2 with this bound gives an exponentially small tail $C |c_{N,j}| e^{-c L}$ in variation. Take $L$ a sufficiently large fixed multiple of $y$ for the requested $P$. This proves (1) including the finite-stencil assertion. The strip outside a plateau of physical radius $r_0>0$ about $o$ can similarly be removed for fixed $r_0$, first at fixed period. Only the error estimate uses the separation from its edge.

For example, with a smooth multiplier $F$ and three equations the subtraction consists of the exact finite sums on the kept domains with multiplier
$$
     F(ao,\ldots,ao)+a\sum_{\ell=1}^6 \partial_\ell F(ao,\ldots,ao)
                                                       \cdot \delta_\ell .
$$
Here $\delta_\ell$ are the three site and three root displacements in bonds, one being zero. Extra arguments of $F$, if present, are held fixed. The signed shuffle, actual $e$, distinguished spin factor, polar derivative from (6), rough mask and complementary coefficient are unaltered. No division by a fermion determinant, or by a conditional contact value, appears. This defines a finite scalar in **the three deleted fermion slots**. It remains a function of the original links.

## 4. The extra elementary rows

The other two grids have fixed positive physical widths, and these and the prescribed rays obey a deterministic pointwise $C a^2$ bound without their slot powers. The sixteen local columns of Table are bounded by $C a^2\sqrt y$ for large $y$ everywhere, and by $C a^2(1+S_N)$ when their finitely many defining faces are below the startup threshold. This follows from their definitions in [Moments section 2](../overlap_spectrum_moments_dec25.md). The polar and ordered unit vectors use the bounded rank convention. The scaled curvature or first face has the stated good-event bound since $1/g_0=O(\sqrt y)$.

When any such row participates, estimate it in the supremum position at each site. Other such rows can use the same good-site bound, giving counting square norm at most $C_d(1+S_N)$ per row. For the remaining path factors apply the root proof of (3) with just those factors, bounding the additional columns in norm **before** Haar averaging. More explicitly, for fixed history and root rotations, the extra factors can be pulled out as bounded external tensors at the three fixed sites. Apply the argument to the array with their indices open, which has fixed dimension. If a deterministic multiplier depends on the extra root positions, keep them fixed in this calculation. The extra grids have a bounded number of choices at fixed sites, as do the ray and local data. On the union of bad-face events use deterministic envelopes for all rows and Cauchy–Schwarz with the event mass for $Y[Z_{\rm c}]_I$. At each triple of sites this costs a fixed polynomial in $y$ times $e^{-S_N^{3/2}/2}$ and the original $a^2$ from the designated factor. Apply (4) with the same $a^2$ and deterministic polynomial losses. Sum over $o$ by the two square norms and then over offsets. The result is
$$
                     C |c_{N,j}| a^2 y^{o(1)}
                          =O(a^j y^{-1/2+o(1)}).                              \tag{7}
$$
For the jet error $O(y^{-1/2})$ of section 1 when one of these extra rows is present, (7) alone gives $O(y^{-1/2+o(1)})$ at $j=0$. For a sharper bound with actual $O(y^{-1/2})$, use the next observation.


A local column has its root at its site. Moreover the counting square norm of an extra column has bounded $L^p(|\rho_t|)$ moments for every fixed finite $p$. This is deterministic for rays and the two extra grids. For a local column $v$ use the mixed pair with the same real local column and the transformed conjugate spin profile $C\bar v$, so $v^T C^{-1} C\bar v=\|v\|_2^2$. These are allowed by Table (1), with copy labels and no noise. Expand finite sums first. The pointwise norm of the individual local color column is invariant under the fine rotations. Thus one can keep that norm as a multiplier in applying the fixed-history Haar calculation for the other rows. For (5) with a charged path row, put its $D_r$ in the supremum position and the others in the two counting norms, then use Hölder for the integrated norms. For a charged ray or extra grid its weighted supremum in bond units is $O_d(a^{2-r})$, bounded for $r\le2$. A charged local row has zero root displacement. Terms involving the offsets alone may use any uncharged bounded supremum and the remaining counting norms. This proves the sharper jet estimates, including the bounds for individual coefficients. The same polynomial losses in (4) are harmless. The asserted smallness of the **whole** term (7) requires only the weaker good-face bound.

## 5. The leading transported kernel

For each assignment and $l,m$ use the infinite flat derivative with the same spacetime and charge matrices. It is a three-index invariant color tensor at $o$ as in [nearest (2)](nearest.md). Instead of following each original row path to its endpoint $u_i$ and using the actual derivative to contract, transport its root data directly to the frame at $o$. Use an ordered coordinate path of shortest coordinate steps on the common local lift, with any deterministic rule at ambiguities far away. For spin signs lift the original three positions and their rows to the frame at $o$ as before. In a local patch the signs just compose. The direct paths here carry color. Keep shortest offsets on the finite lattice for the flat kernel, or extend the sum on the periodic lift with spin transitions. The difference is exponentially small in $d/a$. Keep all original prefactors except for dividing out $c_{N,j}$ in this comparison. Denote the prescribed flat contraction by $\mathcal L$, with the same complement. Then
$$
           \|\mathcal T_j/c_{N,j}-\mathcal L\|_{\rm var}
                                              \le y^{-1/2+o(1)} .             \tag{8}
$$
The additional types of section 4 may be set to zero on the right. For a bounded multiplier no Taylor expansion is needed in (8).

To prove (8) truncate (6) at $L=\lceil C_0\log y\rceil$ with $C_0$ large enough to give an $O(y^{-2})$ scaled error for the actual and flat coefficients. Use a box about $o$ of radius $C(1+\lceil y^{1/4}\rceil+L)$ with a fixed enlargement. On a good box, choose coordinate tree gauge based at $o$, so every such tree path has color one. The link deviations at distance $r$ are bounded by $C(1+r)\tau(y)$ in this gauge. Indeed compare the two coordinate words for adjacent sites by moving **one** step across at most $C(1+r)$ other steps, then cancel inverses. Each swap costs one conjugated plaquette. More generally an arbitrary monotone path from a nearby root to $u_i$, preceded or followed by the two coordinate tree paths to $o$, costs at most
$$
             C \tau(y)\big((1+L)^2+(1+d_i(X_i))^2\big)                         \tag{9}
$$
in operator distance from identity by sorting the word and canceling backtracks. All squares stay in the enlarged box. If $d_i> y^{1/4}$ simply use two, bounded by the same expression with $\tau$ replaced throughout by $C S_N/\sqrt y$. This also covers any rule for distant direct paths.

For the derivative kernel itself, every term of the truncated polynomial is confined to $C(1+L)$ about $o$. Compare to the free periodic operator in the same spin lift on the full torus, which agrees locally with the infinite stencil. Telescope each product in the differentiated (6), retaining each power of $B$ in operator norm. Only differences on links in that small box can occur. Restricted differences of the Wilson matrix and its single-link derivative, also the inward adjoint conversion, cost at most $C(1+L)^2\tau(y)$ by finite hopping range and the preceding gauge bound. This restriction is valid inside the telescoping identity because every reachable chain from the differentiated link in the truncated product stays in the box. Equivalently insert coordinate projections to a sufficiently enlarged box around the differing factor. All outside powers have norm at most one and there are at most $C(1+L)^3$ choices of summand and differing factor. The kernel difference is thus at most $C(1+L)^5\tau(y)$ for any tested block. A direct estimate on the absolute coefficients of an expansion into individual Wilson paths would not have this property.

These comparisons are covariant estimates in the three root frames. Use section 2 on the resulting errors at each of the $O((1+L)^8)$ offsets, charging at most one root with $r=2$ by (9). The bad-box bound is superpolynomially small in $y$, including all deterministic row losses by (4) and the flag bound, before summing the local estimates over $o$ by the two counting norms. This proves (8). One can also use $Y[Z_{\rm c}]_I T$ for the complement of $\mathcal L$ with additional scaled error $O(a^{1/100}(1+y)^C)$. This simplification is optional.

With no other reading at the three roots and with the remaining evaluation invariant under each fine gauge rotation, the exact root average kills a summand unless all three roots coincide. This follows because otherwise a singleton adjoint occurs. At a common root all three forward color changes to $o$ cancel in the invariant tensor (choose the same direct path for equal roots). Equation (8) is then an explicit deterministic flat spin and color kernel against that invariant complement. For an open complement or a test using the root frames this last simplification is generally false.


## 6. Sharp width threshold and explicit fixed rows

Here is a criterion for **discarding** the raw term rather than retaining its coefficient. Consider the deterministic tree subspace with the following three strengthened budgets, where $s_i\ge0$ are fixed:
$$
                \sum_{h,X}(ah)^{-2s_i}|w_{i,h,X}|^2\le1,
                     \qquad s=s_1+s_2+s_3 .                                  \tag{10}
$$
For fixed physical data sum over the physical widths $u=ah$ and restrict to those available at each cutoff as in [Schedule section 5](../overlap_joint_schedule_limits_dec26.md). Use the noiseless rows in the lower examples. The upper bounds allow the same path generality as section 1.

* If $j\ge2$, all raw terms go to zero uniformly with the original budgets.
* For $j=0,1$, the raw term goes to zero for every fixed triple in (10) **if and only if** $s\ge 2-j$, in the sense that below this threshold there exist divergent examples already in the unmasked vacuum coefficient. At or above the threshold the bound is uniform $O(y^{-1/2})$ except at $j=0$ and a permutation of $(2,0,0)$. There the uniform bound is $O(1)$, **sharp**, while each fixed triple still gives $o(1)$.
* Below threshold the uniform upper bound $C a^{j-2+s}y^{-1/2}$ is sharp in order. The examples use the output and current convention of [nearest](nearest.md), a fixed smooth test equal to one near the two sites, no complementary mark and $\sigma=1$. The unscaled lower claims use the sufficiently large selected periods in Modulus (3). No lower claim is made for an arbitrary mask, charge channel or complement.

### Upper estimates

Write $b_{i,h}=(ah)^{-s_i}(\sum_X|w_{i,h,X}|^2)^{1/2}$, so $\sum_h b_{i,h}^2\le1$. For a single triple of sides, put the largest $H$ in counting supremum and the others in counting square norms. Disjointness at each width and Triple (3) give a bound before the prefactor of
$$
                       C H^{-2} \prod_i (a h_i)^{s_i} b_{i,h_i}.               \tag{11}
$$
This deterministic bound works inside the original full complement by Complement (1). If $s<2$, sum (11) by $H$. There are $O((1+\log H)^2)$ choices for the other two sides and $\sum_{H\ {\rm ternary}}(1+\log H)^2 H^{s-2}<\infty$. This gives $C a^s$, including the critical case $j=1,s=1$. At fixed period $ah\le d/32$ so larger exponents may always be decreased at a fixed norm cost.

For $j=0,s=2$ and all exponents positive, fix the order $H\ge h\ge k$ and correspondingly order indices $1,2,3$. After removing $a^2$ the side factor is
$$
                b_{1,H} b_{2,h} b_{3,k}
                         (h/H)^{s_2}(k/H)^{s_3}.
$$
The last two geometric kernels on ternary indices have finite row **and** column sums. Convolution with each maps $\ell^2$ to $\ell^2$ by the triangle inequality. Sum the two resulting sequences in product by Cauchy–Schwarz, with $b_{1,H}\le1$. For precisely two positive exponents $s_1,s_2$, order just their two widths $H\ge h$. Estimate the entire zero-exponent row at once by the square bound (2)–(4), the $H$ row in supremum and the $h$ row in its square norm. This gives $C a^2 b_{1,H} b_{2,h}(h/H)^{s_2}$ after the site and offset sums. Sum by the same convolution bound. These proofs also cover $s>2$ when two or more exponents are positive, by decreasing exponents first.

If only $s_1\ge2$ is nonzero, put this row in supremum and use (2)–(4) for the other two. The bound after the prefactor is
$$
               C y^{-1/2}\sum_H (aH)^{s_1-2} b_{1,H}.
$$
For $s_1>2$ this is $O(y^{-1/2})$ by the geometric square sum in physical widths. For $s_1=2$ use the $O_d(y)$ count. The resulting bound is $O(1)$ uniformly. On every finite list of physical widths it goes to zero and the remaining cost is at most a constant times the square tail of that **one** row in norm. This gives the fixed-data result. The same density argument, now with (11) for $s=0$ before the prefactor and with $H\to\infty$ on fixed physical widths, proves the scaled fixed-data assertion of section 1.

### Nonzero and divergent examples

Use a common cell corner at zero and the sites and components in [nearest section 1](nearest.md#1-normalization-and-the-component). A smooth test in a lifted neighborhood can be used also when the origin is a cut. The three unit spin-color profiles before $C^{-1}$ are the indicated basis vectors multiplied by $C$. Choose a bump in each scaled reference cell taking value one at the specified relative site ($0$ or $b/3$), zero at the other side-three sample sites and bounded by one. The restriction of a smooth bump in the ambient coordinates suffices at a cell face. All tree paths at side three used here stay on the same lift. Take three independent labels, declaring the desired $j$ to be ordinary. At this side only the three prescribed sites occur. By (8), common-root cancellation and the normalized empty evaluation, their contribution with unit weights in the original budget is
$$
                      c_{N,j}\,3^{-6}\,[K_*+o(1)].                            \tag{12}
$$
The error here is relative to the displayed prefactor, by applying (8) **on these individual unit rows**. In particular there is no division by a small weight inside an absolute error estimate. The same argument in the vacuum can be read directly from the bounded finite-site comparison (6)–(9). With $w_i=(3a)^{s_i}$ this proves sharpness of the subcritical uniform bound. It also gives a scaled unit-ball lower bound in the original space.

At the exceptional corner with $s_1=2$, use the first leg at site zero and the other two at $b$ as above. At the given cutoff allow every ternary side $H\ge3$ through $n/32$ on leg one, always at root zero and with only the initial site selected. There are $m\asymp y$ such sides. Use $w_{1,H}=(aH)^2/\sqrt m$. These are legitimate unit-ball tests, for example with sufficiently narrow smooth bumps for this particular finite list of sides. The first leg at the origin is now exactly $a^2\sqrt m$ in place of $3^{-2}$ in (12). The lower bound is of order one. Relabeling gives the other exceptional corners. This example concerns the norm, not a fixed sequence of profiles.

For divergence on fixed inputs use the **increasing ratios** $L_N=a_{N-1}/a_N\to\infty$ of [the schedule](../overlap_schedule_step_dec26.md), blob `6733e4b85872a5f19ef58c725d7b51242c4d2bd8`, or the subsequence version below. For all sufficiently large $k$ use the one physical side $u_k=3a_k$ at root zero, the same three scaled bumps and
$$
                     w_{i,u_k}=\frac{u_k^{s_i}}{2k}.
$$
This is a fixed physical row with budget (10). The sides are aligned since the ratios are powers of three. At cutoff $N$ all future sides are absent, and the current side contributes exactly (12) times $(3a_N)^s/(2N)^3$. Terms involving any earlier side are smaller in total by a factor tending to zero whenever $s<2$. Indeed for the earliest index $k<N$ in the triple, $H=3a_k/a_N\ge 3L_N\,3^{N-k-1}$. Divide (11) by the current weight product. Up to a constant the result is bounded by
$$
                (1+N-k)^3 H^{s-2},
$$
since $N/k\le1+N-k$. There are at most $3(1+N-k)^2$ triples for this earliest index. The sum is $O(L_N^{s-2})$. Thus at $s<2-j$ the magnitude grows like
$$
                   a_N^{j-2+s} y^{-1/2}N^{-3}
$$
up to two positive constants. The exponential in the inverse spacing beats the polynomial since $N=O(y)$ and $y$ grows proportionally to $\log(1/a_N)$ up to an additive constant. This proves divergence **along the whole increasing-ratio tail**, without choosing moving rows or relying on unknown offset signs. If one only assumes ratios at least three, choose a subsequence with successive spacing ratios tending to infinity and repeat the fixed construction using its sequence index. This gives the obstruction at least on that subsequence.

These examples address the specified direct three-hit term. The completed prescription of [Triple section 4](../overlap_ward_contact_triple_dec28.md) removes it and its inverse restores it. The bounds here describe what the restored term contains. They do not show divergence of a Ward identity with all its terms, or prove that the restored scalar can be replaced by a number independent of the remaining history.
