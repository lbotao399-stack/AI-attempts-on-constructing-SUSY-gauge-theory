# Review of the U03 scalar tail, inherited sectors and clover transport

**Disposition.** The $57/100$ gain in 103 is correct under the cited marked estimates. It bounds the change of the integrated connected coefficients when one restores a specified scalar tail at one fixed fit and one common vacuum. The five-sector calculation applies to the unmarked principal singleton under the stated cancellation hypotheses. The order and direction of 103's fixed-bare-word test are correct. The later common-history results resolve that test on the two current directions, subject to additional analytic hypotheses.

* [Scalar tail proof](TAIL.md) gives the full induction and a stronger estimate $C_B r^2(2/L)^t/(1-2/L)$ on the original subtraction. Its intermediate estimate keeps the original test norm. It also gives a smaller-radius bound on the full physical logarithm and a uniform estimate for the same scalar perturbation at all measured stops under APContinuation.
* [Fixed bare directions](CLOVER.md) proves $\|v_N(A S+B T)\|\asymp |A-B/2|+\beta_N|B|$ on the common selected path. Thus the original $S_\mu$ has bounded reference cost. The trace component $T'_\mu=T_\mu+S_\mu/2$ has cost of order $\beta_N$. A single fixed reflected test distinguishes these growth rates. A scalar open-letter wave cannot account for their relative amplification.
* The [source inventory](SOURCES.tsv) records the pinned public originals, with one-based inclusive lines. Numbers 103 and 170 refer to the proof sections in this package.

## 1. Parameters and quantifiers

Use APTarget 31–68 and APHierarchy 31–64. Fix periodic gauge links, trivial center, the original compact gauge weight and smooth collar, one massless adjoint Majorana, the half overlap, the original Berezin orientation and positive exponent. Keep all saturated terms. The placements must respect signed permutations as in APTransfer 21–74. The spin sign on winding $w$ is $(-1)^{\sum_\mu w_\mu}$ in both physical and comparison histories. The wave test uses the two momenta $\pm(\pi/n_0)(1,1,1,1)$. Local estimates carry over by APHierarchy. One cannot identify the two fitted vacua or substitute the earlier wave condition.

Fix the six regular derivative orders and all cover reserves, then take $L=3^{k_0}$ large, $h$ large, the coupling delay $x$ large and $n_0=32\cdot3^{j_0}$ sufficiently large, in this order. Use $d=3^i$, $a_s=(n_0L^s)^{-1}$, $V_s=(d/a_s)^4$. Auxiliary levels run from $N$ down to zero. Measured ternary levels can run to $J=i+j_0+k_0 N$ by $3^J\le d/(32a_N)$. The two operations have different kernels. Keep the fixed unmarked fit $\beta_0=x_*$ and $W^\chi_{q_f}(E'(z_s))=0$, with the same scalar extraction and masks on numerator and denominator. Keep the selected cutoff limits first at each fixed period, then the selected period limit. The vacuum lower floor has an onset at each period. A fixed compact box excludes the growing calibration $f(y/d)$.

Write $\ell=11\log L/(3\pi^2)$, $x_s=x+s\ell$, $S_y=\exp((\log\log y)^2)$, $b_s=\lceil(\log x_s)^2\rceil$, $t_s=S_{x_s}/\sqrt{x_s}$. At $s+1\to s$ put $y=x_{s+1}$, $t=t_{s+1}$, $t'=t_s$, $r_s=t'/t$. The fluctuation unit $y^{-1/2}$ differs from the bare coupling in [the clover proof](CLOVER.md). Direct differentiation gives
$$
 (\log\tau)'(y)=\frac{-1+4\log\log y/\log y}{2y},\qquad
 1\le r_s=\sqrt{1+\ell/x_s}\,\frac{S_{x_s}}{S_{x_{s+1}}}
 \le\sqrt{1+\ell/x_s}
$$
after the delay, since $\log y>4\log\log y$ eventually. Take $x\ge\ell/3$ for the upper bound two, or increase it for $5/4$. A fixed numerical threshold independent of $L$ would not suffice. On any interval the ratios telescope exactly to $t_s/t_{s+j}\le\sqrt{1+j\ell/x_s}$.

## 2. The five sectors

Inherited 14–71 takes the zero-wave difference of two regular logs with the **same** exceptional data $K$. Each short scalar has zero value and zero Hessian on affine pairs at identity. Color invariance kills its first derivative there. The *sum* of short lifted flat two-slot coefficients has zero projected symbol and four zero first momentum derivatives at zero. These hypotheses have distinct uses. In the principal singleton only, slots open or pair internally. Charge zero modulo four excludes odd arities and requires opposite types at arity two. Let $n$ count the input cover, $l$ input slots and $m=4,5,6$ the tested gauge derivative order. Constants on the leading terms precede $L,h$. The table includes the cost of changing anchors, normally $L^4$. Displaying $r_s\ge1$ in an upper bound does not assert an equality of row norms.

| Sector | Bound relative to the input, before delayed errors | Reason |
|---|---|---|
| $n^3\ge L$, including winding | $C(Cr_s)^m 15!/(p_0^{15}L)$ | After reserving the old exponent, $e^{-p_0 n}\le15!/(p_0 n)^{15}$ and $n^{15}\ge L^5$. |
| Short, $l\ge4$ | $C(Cr_s)^m L^{-2}$ | $L^4(CL^{-3/2})^l$ with $CL^{-3/2}\le1$. |
| Short, two contracted | $C(Cr_s)^m/L$ | Choose $h$ after $L$ so the pairing costs $b_L/h^2\le L^{-5}$. |
| Short scalar | $C(Cr_s)^m L^{4-2m}$ on the reduced high derivative | The full norm uses Inherited 189–203, namely $L^4[CL^{-5}+C_L(1+b_s)^C(t+S_y^{-2})]$. |
| Short, two open | $C(Cr_s)^m L^{1-m}$ on the nonflat high derivative, $C/L$ on the aligned flat sum | Two ends cost $CL^{-3}$. The full nonflat norm uses $CL^{-2}$ on the coefficient, and the flat term requires the two projected moments. |

### Differentiating at the noisy point

On the short protected unrepaired lift use the fixed frame at the evaluation point and hold the inspected Gaussian coordinates $Z$ fixed. In normalized logarithms $U_e=\exp(tu_e)$, Linear 263–329 and Inherited 213–313 split a first sensitivity into $c_i+p_i+e_i$, where $c_i$ is constant by link type, $\|c_i\|\le Cr_s/L$ and $\|p_i\|\le Cr_s/L^2$ in the weighted directions. Terms containing $e_i$ or a higher sensitivity have a small factor bounded on the inner range by
$$
 C_{L,h}(1+b_s)^C\big(t+S_y^{-1}(1+|Z|)^C\big).
$$
Integrate the discarded Gaussian range with the prescribed tail bounds. Changes of derivative frame, positive kernel or marginal density derivatives and differentiated path transports carry small factors as in Inherited 138–178. In the leading scalar derivative only the $m$ first sensitivities remain.

Choose a site-linear potential $\phi$ vanishing at the root whose gradient on the patch is $c_i$. With the corresponding sign define
$$
 Y_e(u)=\left.\partial_\lambda\right|_0 t^{-1}
       \log(e^{\lambda t\phi_x}e^{tu_e}e^{-\lambda t\phi_y}).
$$
The parameter derivative cancels $t^{-1}$, $Y(0)=c_i$, and each positive $u$ derivative supplies a factor $t$. The guarded chart and its weighted coordinate changes cost at most fixed powers of $1+b_s$ here. Integrating the first derivative and bounding derivatives through five yields
$$
 \|Y-c_i\|+\sum_{j=1}^5\|D^jY\|\le C_L(1+b_s)^C t.
$$
For a scalar $f$, differentiate $Df\,Y=0$ at the actual field, writing $W$ for the indexed list of $m-1$ other directions. The exact identity is
$$
 D^mf[c_i,W]=D^mf[c_i-Y,W]
 -\sum_{\varnothing\ne I\subseteq W} D^{m-|I|}f[D^{|I|}Y[I],W\setminus I].
$$
Every term is a delayed error. Replace the constant directions in succession. The remaining scalar jet costs $\|D^mf\|(Cr_s/L^2)^m$. This uses at most six derivatives of $f$ and five of the infinitesimal gauge action. A finite Taylor bound at identity alone would not justify this estimate. For the two open ends one may retain the weaker $Cr_s/L$ per first sensitivity on the transported nonflat tensor. The full lower-order estimate still needs the separate arguments of Inherited. No moving good-set indicator is differentiated.

### Flat sum, errors and paths

Transport the input indices to the same root, with inverse transports on the adjacent ends and all paths included in the guards. Restore a common output indicator and transporter, assigning failed comparisons to their flagged terms. Complete the numerical flat kernel sums by adding and subtracting their omitted tails on that same hull. At the incoming width $M$ let $J(z)$ be the Fourier coefficients of $(1-P_M)kP_M$. Both band factors are differentiated in the two moment conditions. Since $\sum_zJ(z)=\sum_z z_\mu J(z)=0$, replace a shift on the second end by $T_z-1-\sum_\mu z_\mu\nabla_\mu$. Cancellation (2) bounds the resulting weighted row by $C/L$ times the input row **before** truncation in the output displacement. Signed translation averaging pays the original anchors once. Restoring the two slot weights cancels the row's $h^{-2}$, and derivatives of the canonical transporter cost $C(1+b_s)^C t'$. There is no second output band projection, extra $L^4$ count or power of $b_s$ on the leading flat sum.

For $d_I$ distinct inspected real coordinates the absolute complex marginal loss is at most $\exp(9d_I/(1+\log y)^{60})$. By Components 148–163 it is charged to cover and length reserves, since $d_I\le C_L(1+b_s)^4$ times the enlarged cover. It cannot be replaced by a fixed constant on unbounded covers. Keep the same inspected list, Gaussian moments and compactly contained chart in the differentiated estimates. Nonprincipal terms cost $p\,y^{-1/2}\eta$ for input budget $\eta$. With the other errors of Inherited 451–460 the full regular bound is $(C_A/L+o_{L,h}(1))\eta$ after delay.

For a diagonal path $X_i\le a_i r_i^m X_{i+1}+b_i'$ with nonnegative factors, iteration gives
$$
 X_0\le\Big(\prod_{i<N}a_i\Big)(t_0/t_N)^mX_N
       +\sum_{j<N}\Big(\prod_{i<j}a_i\Big)(t_0/t_j)^m b_j'.
$$
If $a_i\le\theta<1$ the kernel is bounded by $\theta^j(1+j\ell/x)^3$, which is summable. The endpoint remains at finite depth. On a path with changing orders use $r_i^6$ and still count branches and forcing. This diagonal calculation alone gives no full transfer estimate.

### What changes at a mark

Linear (1) is per prescribed child root. Its leading odd reading is $L^{-3/2}L^{-2}r_sP_{7/2}G$, and the even pair reading is $L^{-3}P_3G$. An odd one-slot coefficient vanishes at flat links and can be nonzero at the noisy evaluation point. A marked short scalar has its value removed, without the general affine-pair hypothesis. Local 302–355 gives a rough $CL^{-3}$, and Linear 358–397 gives $CL^{-4}$ for that scalar. Tests (3) gains $L^{-9/10}$ on the constant-reading complement. The child count enters only on summing these maps. The unmasked microscopic clover on failure uses Insertions' compulsory flag and its value bound. A uniform differentiated bound on failed links is unnecessary.

## 3. Bare orientations and divided inverse moments

Equations (1)–(2) of [the clover proof](CLOVER.md) distinguish the two directions of transport. One-step inequalities leave the cumulative product undetermined. The additional common-history estimates give (8) there on the two current directions. Count the wave exactly once. Keep the measured ternary step separate from the smooth auxiliary step.

Six gauge derivatives on regular coefficients, six exterior variables and a sixth moment of a divided inverse entry refer to three different operations. In particular, bounded finite-cutoff undivided coefficients follow from bounded rows, bounded operator entries and finite cofactor expansions. An inverse-moment argument would require a separate estimate near rank loss. These observations imply no uniform moment bound.

Tower (2) restricts the entire complex measure to the measured algebra. A singular part can gain a density on that algebra. Tower (3) controls the discrepancy term with the leading term treated separately.

## 4. Formal scope

The pinned U03 map separates the actual fitted trajectory, scalar offset, complete native history and reflected physical source registration. The algebra in 103 is useful at that boundary. `Jet.actual_jet` accepts the error and derivative bounds, `diagonal_path` iterates a diagonal majorant, and `Clover.match_iff` and `fixed_word` use finite transport data. `Chain` takes the analytic inequalities as hypotheses. `physical_tail` and `connected_tail` require localization and, for the latter, the common inverse identities and coefficient reading. The positive-degree Euler calculation in `same_vacuum` yields the log difference after division by degree. These implications do not supply the physical estimates, the actual consecutive fitted regulator, or its interoperability with every measured level. The two extensions in this review are English proofs under the listed primary results. They make no claim of a new formal regulator construction, an unconditional Ward normalization or a choice-independent limit.
