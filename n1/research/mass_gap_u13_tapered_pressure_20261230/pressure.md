# A quadratic price for the extra site masses

This specialization uses the existing marked-step estimates on the chosen fixed-ratio trajectory. It is conditional on the actual startup, all-arity steps and terminal estimates below. The [finite determinant comparison](determinant.md) and [probability estimates at supplied pressure](resampling.md) do not need them.

## 1. Statement and exact inputs

Work at fixed physical period, cutoff $N$, mesh $a_N$, inverse coupling $\beta=\beta_N\to\infty$ and fixed terminal scale $s_0$. Use the four antiperiodic spin seams of the selected family. The old masses are $a_j=a_N z_{\sigma(j)}$ with $j=(x,\sigma)$ a site and chirality, copied onto its three complete color pairs. Take $z_\pm\ge0$ in a sufficiently small fixed multiple of the original disk of radius $1/\beta$. Set $m=\max a_j$. In particular either or both masses can vanish. Add $x_j\ge0$ in the **dimensionless microscopic** mass coefficient at $j$, with $a_j+x_j<1$. Write
$$
 H_1=\sum_j x_j,\qquad H_2=\sum_j x_j^2,\qquad X=\max_j x_j.
$$
For [determinant (1)](determinant.md), $x_j=(1-a_j)h_j$.

Use the original fitted unmarked arrays and tests. The parameter $L$ is chosen sufficiently large on the fixed plateau before the delay, $\epsilon>0$ is small as in Sites, $\lambda=3-\epsilon>2$, $q=L^{-\lambda}$, $r=L^4 q$. Write $b_*$ for an upper bound on the cover radii, $b_*=O((1+\log\beta)^2)$, and $P\ge1$ for the initial polynomial allowances with $P=\beta^{o(1)}$. These differ from the taper height $b$. Choose $u>0$ sufficiently small with slack in the actual hit allowance. Assume
$$
 P\sup_{0\le l\le N-s_0}
    q^l\min\{H_1,\ X(1+b_*)^4 L^{4l}\}=o(\beta^{-u}),\qquad
 E_*=P H_1 q^{N-s_0}=o(1).                                         \tag{1}
$$
Then on this tail, with constants uniform in the profile,
$$
 \boxed{0\le M=\log\frac{Z_{a+x}}{Z_a}
 \le C_u\beta^u P^2(1+b_*)^4(H_2+mH_1)+C_{s_0}E_* .}               \tag{2}
$$
The lower bound follows from monotonicity. The ratio is of the two full positive integrals. When $p_a$ vanishes it would be incorrect to drop the new contributions over that zero set in an equality for $Z_{a+x}$.

Here are the inputs, at main `5487f5b6b15cb891b6a3b983a93ee83fa88f0295`.

* [Sites §§1–2](../overlap_adjoint_20261205/overlap_division_sites_dec24.md) gives the actual raw even singlet
  $F_{x,\sigma}=\sigma\sum_{l=1}^3 X_{x,\sigma,1,l}X_{x,\sigma,2,l}$
  with its spin order, charge two modulo four and first-push cost. Use [the complete line source](../mass_gap_d01_vanishing_sea_mass_20261229/source.md), including the unscaled auxiliary mass. Its exponential generates the ordered pairs. Repetition of a raw coordinate vanishes. This is a statement at the empty read. Source rescalings for external rows are not inferred from it.
* [Local (1)–(2)](../overlap_adjoint_20261205/overlap_division_local_dec24.md) gives the output cost for each specified name when the summed hit of all active increments is small. Use a fixed output exponent $A>1$ with $C_A L^{-3}+\varepsilon_{L,h,u}\le q$. This must hold for the complete regular and exceptional coefficients, including compensating masks, with the true overlap test and cover. [Connected §§1–3](../overlap_adjoint_20261205/overlap_division_connected_dec24.md) and [Analytic §1](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md) supply the ordered multilinear convention and arbitrary finite Taylor degrees.
* Use [the original two-sign absolute disk](../post100_actual_physical_source64_20261230/U13/U10-actual-primary-signed-two-mass-family-polydisk-and-quadratic-scalar-source-binding-dec30.md) for the old homogeneous active sector. Its degree-one and higher norm bounds must give the old-only hit with slack, and its compensated terminal empty read has modulus at least $3/4$ on a fixed shrink. In particular the ordinary equal-mass and the pure-sign baselines need their own old coefficients. We do not bound the old scalar by a constant.
* For the extra labels use the [fixed-profile argument of source 68, §§1–3](../post100_actual_physical_source68_20261230/B1/U10-actual-broad-tapered-local-positive-mass-spurion-normalized-source-pressure-dec30.md) and the [pure-sign extension of source 69, §1](../post100_actual_physical_source69_20261230/B1/U10-actual-pure-positive-baseline-tapered-local-mass-pressure-and-pinned-Sites-massless-receiver-dec30.md). Below we derive the required hit bound and use a second occurrence in each extra scalar. The terminal comparison uses the fixed-dimensional absolute evaluation of [Analytic (3)–(4)](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md) with the same compensated output.

The input blobs for Local, Connected, Sites and Analytic are respectively `4eaabd8fabdb19f3d377fe7701b94e11e091efe7`, `410a60374454c009fc491f795d845805283f7f17`, `7f037e7b00c8360ffa27dfb527c7d95d375278cd` and `6479672ca8aa51fca852f510f41868e4f1c445a8`. Sources 64, 68 B1 and 69 B1 above have blobs `1e2d4d76d6b2f31f9db5a0f4c6b054048a5ad5ed`, `2947dc48e3fbbf3365564e81cd0ff859b36721b6` and `89761ba489f67aaf399650b7edf29b1127d712d6`.

## 2. The actual radii and the hit at each level

Use separate mass variables for the two old signs and for each new site and sign. At fixed finite Taylor order the calculation can be done with commuting square-zero names. For a variable of radius $w$ use $J$ names of radius $w/J$ and let $J$ tend to infinity. The weight on its ordinary degree $d$ is $w^d(J)_d/J^d$, tending to $w^d$. This holds for each variable separately by the allocations in Analytic §1. At a fixed site the sum of radii, including copies, remains the prescribed weight. The first push of Sites uses one raw name at its radius and all others at the hit. Splitting a name into copies therefore leaves this input allowance unchanged after summing copies. In that proof a coordinate accepted in the third list is still accepted at most once. Nonzero products of raw pairs at a site contain at most six pairs even with arbitrarily many names. At later steps Local allows any finite number of names. Keep fixed ordered roots, support tests, masks and branch records independently of external names, as required in Analytic §1. This is a polarization argument for coefficients. It makes no numerical homomorphism assumption about the square-zero algebra.

At the true radii, setting the new variables to zero gives exactly the old active sector. Keep its homogeneous mass estimates, including the sharp degree-one bound. Every other term has some new label. For a specified new name $i$ at $j$ of radius $w_i$, Local bounds the sum of active outputs and newly extracted numerical terms carrying it at level $l$ by
$$
                 C P q^l w_i.                                      \tag{3}
$$
Use the stronger output cover exponent $A$ for this bound. Here $l$ counts pushes from the bare input. A fixed first-push factor is included in $C$, and there is no factor $P$ at every step. Extracted scalars never return as active inputs. The same distinguished-name proof works with old ordinary Taylor variables by their ordered coefficient convolution. Old-only factors in a mixed product are at their actual old hit. Keep the new label positions separate, with the same anchored records for all occurrences.

To check the induction, an output contributing at $v$ and carrying $i$ contains the actual parent $j^{(l)}$ in its support. The connected cover of size $n'$ costs at least $d(v,j^{(l)})/[C(1+b_*)]$. The reserve between $e^{A n'}$ and the hit weight $e^{n'/2}$ in (3) gives
$$
 D_{{\rm new},l}(v)\le C P q^l\sum_j x_j
     e^{-c_* d(v,j^{(l)})/(1+b_*)}.
$$
Indeed summing over all new names counts each such coefficient at least once. Each parent has at most $C L^{4l}$ fine sites above it. Shell counting on the current lattice bounds the last sum by $C\min(H_1,X(1+b_*)^4 L^{4l})$. This also bounds the input at $l=0$ after the initial one-site allowance. Thus (1) and the old-only slack justify (3) inductively. The extracted scalar part, after summing copies at a specified $j$, has the same bound with $x_j$ in place of $w_i$.


## 3. Gaining the second amplitude

We now improve the sum of the extra numerical terms. This is the step that gives a quadratic profile cost in (2). Use only numerical coefficients containing at least one new occurrence. Every mass occurrence has charge two modulo four and the extracted scalar has charge zero. Thus there are at least two total occurrences. No isolation condition on the two sites is imposed. Assign each coefficient once to a new occurrence $i$ whose site/sign amplitude $x_i$ is largest among its new occurrences, breaking ties deterministically. Here and below indices $i$ refer to the original variables after summing copies. Every other amplitude in such a term is bounded by $v_i=\max(x_i,m)$. A second occurrence of the same variable is allowed.

Put
$$
 B_0=C P,\qquad \tau=\frac{c_0\beta^{-u}}{P(1+b_*)^4},
 \qquad T_l=\tau/r^l
$$
with a sufficiently small fixed $c_0>0$. For $v_i\ge T_l$ use the actual bound (3) directly. It is at most
$$
         B_0 q^l x_i v_i/T_l.                                       \tag{4}
$$
For $v_i<T_l$ do the following **separate estimate of coefficients at level $l$**.

1. Zero all new variables with amplitude above $T_l$. None of the terms assigned to $i$ use them. Give all remaining new variables and both old site mass coefficients radius $T_l$ at every site where present. These are radii on the dimensionless raw occurrences. They remain fixed for this entire prefix of $l$ pushes.
2. For this bound one can use independent spatial positions for the old occurrences as well. At each ordered operation the homogeneous Taylor coefficient is the sum over its spatial placements. Give each placement the same prescribed amplitude, then use the triangle inequality **for this prefix only**. More explicitly, replace the old variable at sign $\sigma$ by variables $t_{j,\sigma}$ in each raw term, carry out each finite ordered multilinear operation, then set all $t_{j,\sigma}$ equal. This commutes with each linear extraction and convolution by the fixed root convention. The summed absolute cost before identifying the variables majorizes the absolute cost after identification. The formal coefficients do not depend on the chosen test radii. A possible zero amplitude in the real calculation causes no division.
3. At every level $d\le l$ the hit for **all** these marked variables together is bounded inductively by
   $$
      C P(1+b_*)^4 T_l (L^4 q)^d \le C c_0\beta^{-u}.
   $$
   There are two old and at most two new site/sign families per site with summed copy radii of this order. The parent count, support reserve and first push in §2 apply directly. Thus Local gives the absolute sum carrying $i$ at most $B_0 q^l T_l$ also in this enlarged calculation. Old extracted scalars at earlier levels remain outside. No estimate on a terminal partition function at the enlarged radii is required.
4. Restore the true coefficients' weights. The specified occurrence costs a factor $x_i/T_l$. A second occurrence costs at most $v_i/T_l$. Each remaining factor is at most one. Since each summand has nonnegative absolute cost, the sum assigned to $i$ again satisfies (4).

This argument uses the sharp homogeneous old-only estimate through the full flow at the actual radii. The enlarged calculation starts over from the bare input for the one level being estimated. In particular no inflated coefficient, scalar or ordinary trajectory is passed into a later level of the actual flow.

Since $x_i v_i\le x_i^2+m x_i$ and $qr=L^{4-2\lambda}<1$, summing (4) bounds the absolute sum of *all* newly extracted scalars by
$$
      \frac{B_0}{\tau(1-qr)}(H_2+mH_1).                             \tag{5}
$$
See [Tail](WardTaperTail.lean), [Rescale](WardTaperRescale.lean), [Geometric](WardTaperGeometric.lean) and [Scalar](WardTaperScalar.lean). The Lean theorem `scalar_profile` starts with finite coefficient lists, their two bounds at true and enlarged radii and the nonempty list of remaining occurrences. The charge and analytic arguments supplying those hypotheses are above. Arbitrary finite truncations can be used, padding with zero coefficients carrying a dummy second occurrence. Taking suprema of finite nonnegative sums gives the same bound for the absolute series.

## 4. The old scalar cancels before taking absolute values

Denote the old numerical scalar by $A_0$ and the extra one by $A_x$. At scale $s_0$ write the two partition functions, divided by the same massless reference, as $e^{A_0}G_0$ and $e^{A_0+A_x}G_x$. These expressions are the evaluations of the ordinary absolutely summed coefficient series. Formally they hold at each Taylor order by scalar extraction. The finite bare polynomial and absolute convergence at the stated radii justify evaluation. Neither the sign nor the size of $A_0$ is needed.

By (3) the sum of the remaining active increments with a new name at the fixed terminal scale is at most $C E_*$. The local hit and the full weighted sum at that fixed volume satisfy the same estimate. In the absolute regular exponential and packing sum the difference contains at least one new active occurrence. Dropping compatibility in the majorant and keeping the old-only terminal bound costs at most $C_{s_0}(\exp(C_{s_0}E_*)-1)$. This is exactly the fixed-volume difference estimate used for the residual in Analytic (4). It yields $|G_x-G_0|\le C'_{s_0}E_*$ for small $E_*$. With $|G_0|\ge3/4$,
$$
 \log(Z_{a+x}/Z_a)
 \le |A_x|+\log(1+|G_x-G_0|/|G_0|).
$$
Equation (5) proves (2). In particular a fixed terminal multiplier left over from two unrelated upper bounds would not suffice for the small-set conclusion below.

## 5. Count the links even when far apart

Take the everywhere-positive taper of [determinant §4](determinant.md#4-individual-displaced-links-including-the-tails) on any fixed set of $k$ links with a common $b=\beta^{-p}$. Then $X\le b$, $H_1\le C k b$, $H_2\le C k b^2$. For all $l$,
$$
 q^l\min\{k,(1+b_*)^4L^{4l}\}
 \le k^{1-\lambda/4}(1+b_*)^\lambda .
$$
This follows by interpolation with exponents $1-\lambda/4$ and $\lambda/4$. It needs no containing cube. If $k\le C\beta^\gamma$, $p>\gamma(1+\epsilon)/4$, choose $u$ strictly below the difference. On the specified trajectory $\log\beta=o(N)$, $a_N$ decreases geometrically and $s_0$ is fixed. Thus the terminal term is smaller than any power of $\beta^{-1}$, and (1) holds. We obtain
$$
                  M/k\le \beta^{-2p+u+o(1)}.                       \tag{6}
$$
The inequality absorbs constants by the $o(1)$ in the exponent. The mixed term with $m\le C a_N/\beta$ is negligible here.

For nonoverlapping incident plaquette sets the [resampling estimates](resampling.md) now have the following consequences.

* For each fixed $\gamma<1/2$ take $k\le C\beta^\gamma$, $p=1/4$, and $0<u<\min(1/2-\gamma,\ 1/4-\gamma(1+\epsilon)/4)$ within the available slack. Both the joint total variation of the exchange and the averaged full conditional relative entropy are $O(k\beta^{-1/2+u+o(1)})=o(1)$ by (5)–(7) there. The estimate is simultaneous over positions in the sense of a uniform bound for each deterministic mask.
* For each $\gamma<2/(1+\epsilon)$ choose $\gamma(1+\epsilon)/4<p<1/2$. Then $M=o(k)$ and $\overline K=o(k)$. The relative entropy per selected link tends to zero. The exponential comparisons (8)–(9) there hold at their stated rates. Small entropy per link does not alone give small joint total variation for these larger masks.

For general link sets there is still a normalized translation estimate. If the chords in a fixed comparison are at most $\beta^{-d}$, (6) and determinant (6) give total log cost $O(k[\beta^{-2p+u+o(1)}+\beta^{-2d+2p}])$ before the gauge saving and the number of translations. For example for $d=1/2$, $k\le C\beta^{1+\eta}$ and $0\le\eta<(1-\epsilon)/(3+\epsilon)$, one can choose
$$
          (1+\eta)(1+\epsilon)/4 < p < (1-\eta)/2
$$
and sufficiently small $u$, giving $o(\beta)$. A discretization with $\exp(\Theta(k\log\beta))$ choices would still have to pay its own entropy.

No conclusion here provides the complete generated-step supplier, a physical rank-changing competitor, or the pure homogeneous quadratic scalar. In particular (2) leaves the old measured scalar exactly where it was.
