# Dividing by the physical vacuum on an increasing schedule

This gives a direct vacuum estimate for the [simple-group fit](simple_flow.md). The increasing order is used from the start. The device is to allow an arbitrary finite number of additional steps of the **lowest** order at the large-spacing end, solely in the proof. This keeps the actual high-frequency operations identical in each comparison. We also give an exponential tail estimate and a selection common to several models. A transfer to a *previously specified* SU(2) trajectory is a different question, treated by [Schedule common](../overlap_schedule_common_dec26.md) with its extra inputs.

## 1. Statement

Use the hypotheses of [Start](simple_start.md) and [Flow](simple_flow.md) including the reference revisions, the original supported weight and one massless adjoint Majorana. Take $G$ compact, simply connected and simple, $d=\dim G$, and $L$ a faithful unitary representation. The discrete indices $s=0,\ldots,N$ increase towards the ultraviolet. Use all four antiperiodic signs, physical periods $3^i$ with $i\ge0$, and take $n_0$ the least 32 times a power of three above either $b(x)^2$ or $x^{1/8}$, $b(x)=\lceil(\log x)^2\rceil$. Use the second choice for the [periodic comparison](simple_periodic.md). Denote the actual sides by $n_s(i)=3^i n_0 M_{0,s}$ and $V_s=n_s(i)^4$. Choose the reference $x$ sufficiently large as in Flow. The ratio $L(j)$ at order $j$ is distinct from the link representation $L$. Use the gauge kernels, tags and **raw** fine tree of [Integrand section 1](../overlap_occupied_integrand_dec24.md). The choices affecting these exact operations, including the repair caps and clipping in [Bands section 4](../overlap_schedule_bands_dec26.md), are fixed from the index and adjacent data before placing the plateaus.

Write $u_s$ for the total scalar of Flow (9), $\mathcal H_s$ for the undivided density with values in the fermionic exterior space, and $\mathcal Z$ for the original full partition function, including the initial gauge constant. On the fitted disks put
$$
   R_x=\frac{x}{8(1+\log x)^{30}},\qquad \beta_0=x+R_x z,\qquad
        D_{i,N}(z)=e^{-u_0}\mathcal Z,\qquad |z|<1 .               \tag{1}
$$
The angle is zero. Use Haar probability and the auxiliary reference tag laws at every held level.

**Result, conditional on the stated integration inputs.** There are constants $M,A$ depending on the fixed model, initial choices and $x$, independent of $i,N$ and of the later plateaus, such that $D_{i,N}$ is holomorphic on the disk, positive on its real part, and
$$
 \sup_{|z|<1}|D_{i,N}(z)|\le e^{M V_0},\qquad
 \max_{|y|\le1/8,\ y\text{ real}}D_{i,N}(y)\ge e^{-A V_0}.         \tag{2}
$$
For real $t\in(0,1/8)$ set $E_{i,N}=M-V_0^{-1}\log D_{i,N}(t)$. There exist explicit $\lambda>0,K<\infty$ such that
$$
             8\int_0^{1/8}\exp(\lambda E_{i,N})\,dt\le K.           \tag{3}
$$
The estimate holds separately at *every* depth and period. There is a common subsequence of any prescribed depths, independent of $t$, and for almost every $t$ a subsequence of any prescribed increasing period exponents with
$$
 \begin{aligned}
   e^{-u_0}\mathcal Z&\ge e^{-C_t V_0},\\
   -V_s^{-1}\log(e^{-u_s}\mathcal Z)
        &\le C_t M_{0,s}^{-4}
           +\sum_{a<s} C'_{J_{a+1}}(1+\log x_{a+1}) M_{a,s}^{-4}.
 \end{aligned}                                                       \tag{4}
$$
This holds beyond a depth onset at each selected period, uniformly in the remaining depth and in $s\le N$. For **every** fixed period the same statement holds with a period-dependent constant. The three conditions of Flow hold simultaneously. The same parameter $t$ and the same two subsequences can be used for countably many specified models with their own reference intervals and constants. For any finite list one may take common spacings by taking common sufficiently large choices at each index.

In particular at a fixed physical period and a fixed level the entire divided density $\mathcal H_s/\mathcal Z$ is bounded in essential supremum. Along a further common depth subsequence these densities converge in total variation on all finite histories **below** each fixed level, including that level, with all exterior coordinates. This last assertion refers to the unmarked density. It allows arbitrary bounded Borel tests there. Marked norm estimates and uniform control with increasing volume are separate issues.

The proof uses the small-box estimates of [Ratio section 2](../overlap_schedule_ratio_dec26.md), the alignment idea of [Periods sections 1–3](../overlap_division_periods_dec24.md), [Fixed vacuum sections 1–3](../overlap_order_vacuum_dec26.md) and the zero factoring of [Target section 1](../overlap_division_target_dec24.md). We give the variable-order argument in detail. In particular no comparison of two different fine filters by an approximate scheme change enters (2).

## 2. Add a coarser step in the comparison class

Fix one schedule of Flow with a sufficiently long first plateau and $J_1=J_0=j_0$. Include with it the schedules with $p=0,1,2,\ldots$ extra initial steps, all of index $j_0$ and ratio $L_*=L(j_0)=3^k$. Delay the beginning of the first weight ramp by $p$ places and copy all later data in order. Consider **all** depths, including those ending inside an extra stretch. The constants of the first plateau can be fixed in advance. We explain why the estimates of Flow apply simultaneously.

* For a paired step, the reference value in the longer schedule with one more initial step is $x'_{s+1}=x_s+\ell$, $\ell=B_g\log L_*$. The geometric size and delay inequalities only improve on increasing the reference above their thresholds. The new initial steps themselves are those of the fixed lowest order. Indeed $b(x_{s+1})^2/b(x_s)^2\le 2$ after delay, while $n_{s+1}/n_s\ge3$. All choices in the finite lists of Flow section 4 can be imposed already at $x$ on the first order, including the thresholds at the coarse end of the ramp. The minimum lengths for recovery are preserved. In particular no constant for the length of that plateau is used.
* At a paired level the bands use precisely the product of the filters from the finer steps, not a power of the total width evaluated at a single order. [Bands (1)–(5)](../overlap_schedule_bands_dec26.md) controls the terminal strip and first derivative by $j_0$ regardless of the later orders. The stationary rows are computed downwards from the same bare germ on the shared suffix, with the same quadratic data at the paired output. The recovery argument of [Stationary sections 1–2](../overlap_schedule_stationary_dec26.md) bounds the first-order constants uniformly after an arbitrary number of steps of the first plateau. This includes a history truncated on that plateau. The endpoint estimate of Flow still holds and the lower bound on $x_{s+1}-x_s$ is unchanged.
* Fix all first-index physical operations the same at an interior level and at the terminal level, including the projected read frequencies $Q_s=Q(J_s)$. They exist on the sides in question. Use the same fixed auxiliary collars for each ordered index pair, and take common smaller ones for the first-index uses if necessary. The running threshold $t_s$ affects expansions and estimates. It is absent from the raw-tree substitution and actual gauge likelihood at fixed couplings. The microscopic collar is fixed once.

Thus the holomorphic fit and all first-index bounds in Flow apply with constants independent of $p$. Write $D^{[p]}_{i,N}$ for (1) in this enlarged class. We prove (2) for the entire class by induction on $i$. Only $p=0$ is used in the final choice. In particular we are free to omit a scheduled change of order in a comparison only by moving the rest of the sequence with it.

## 3. Upper estimate and the first boxes

For every $s$,
$$
 \int\langle\Omega_+,\mathcal H_s\rangle=\mathcal Z,\qquad
       \|e^{-u_s}\mathcal H_s\|_\infty
                 \le \exp\{C'_{J_s}(1+x_s)V_s\}.                   \tag{5}
$$
The identity follows from [Start (2)](simple_start.md#2-occupied-rank-and-the-correct-cyclic-average), since every centered substitution preserves the empty coefficient, and the gauge transitions are normalized. For the bound, the clipped price is in $[0,2]$, all stationary rows have their per-site bounds, and the regular and packing costs sum to at most their respective rooted and hit bounds times the volume. Exponentiate these absolute sums. In the coefficient norm a projected creation or annihilation costs at most one in one-particle unit norm. Each gauge likelihood relative to a finite uniform choice is bounded by its list size and the reference orientation uses a unit wedge. This gives (5) with the constants of Flow also in the complex disk used in the fit. The scalar in (1) is holomorphic by the fixed-domain estimates there, or by the physical identity and scalar holomorphy. At real coupling the **empty marginal** after integrating the tags is nonnegative since it is obtained by transporting the nonnegative physical marginal with ordinary gauge likelihoods. The microscopic integral is positive by [Regulator section 2](regulator.md#2-the-one-gluino-result). These facts do not assert positivity term by term in the packing.

Take $i<k$ so $n=n_0 3^i\le 3L_* x^{1/8}$. The free terminal range at every depth has rank $2d V_0$. Its projection to the plus space has least singular value at each antiperiodic momentum at least $c|p_{\rm mom}|$ by the simple pole of [Bands (1)](../overlap_schedule_bands_dec26.md) and the uniform regular bound elsewhere. Thus its graph $X(1)$ over the plus space has bounded site costs,
$$
       \|X(1)e\|^2+\|X(1)^\dagger e\|^2
                 \le Cn^{-4}\sum_{p_{\rm mom}} |p_{\rm mom}|^{-2}\le C' .
$$
Indeed the minimum norm is $2\pi/n$ and a dyadic shell of radius $r$ has at most $C(nr)^4$ elements. The constants depend only on the fixed initial data.

On the chord ball $r(U_e)<x^{-1}$ at every bond the terminal tests pass, and the perturbed projection changes by at most $C/x$ in absolute row and column sums by the path derivative bound. Restricted to the original range it maps onto the new one since the projections differ in norm by less than one. The plus part on this fixed domain now has least singular value $\ge c'/(2n)$. Comparing the two inverses gives $\|X(U)-X(1)\|\le Cn^2/x$. Consequently the paired overlap with the reference wedge is at least $(c'/(2n))^{2d V_0}$. The sign is fixed by the quaternionic orientation. The site bound survives, including on projected sites by the free and perturbed column sums.

Conjugate the excitation exponential by $\bigwedge(1+X(U))$, extending $X$ by zero on the minus space. The inverse is $1-X$ on one-particle vectors, so creations and removals cost a bounded site factor by the two site bounds above. Use this choice in the initial slot weight before delay. The independent stationary graph vanishes at identity and costs at most $C V_0/x$ on this chart. The joint nonconstant relative error of its wedge and the regular exponential, compared to the paired overlap, is at most
$$
             \exp\{V_0(w_0+C/x)\}-1\le1/2
$$
by the two absolute series of [Small (4)](../overlap_division_small_dec24.md), since $w_0\le S_x/x$ here denotes the **regular scale** of Flow, and $V_0\le C_{L_*}x^{1/2}$. There are no flags. The real scalar factor left after $u_0$ is removed is bounded below by $e^{-M V_0}$ by the action bounds in (5), increasing $M$ if needed. The Haar mass per bond in the chord ball is at least $c_0 x^{-d}$ by smooth exponential coordinates. Integrate on this chart and use the nonnegative marginal on its complement to obtain
$$
        D^{[p]}_{i,N}(y)\ge \tfrac12 e^{-M V_0}
                 (c_0 x^{-d})^{4V_0}(c'/(2n))^{2d V_0}
                         \ge e^{-A_0 V_0}\qquad (|y|<1,\ y\in\mathbb R).    \tag{6}
$$
No microscopic chart of volume $V_N$ has been restricted.


## 4. The same fine lattice, including at changes of order

For $i\ge k$ compare $(p,i,N)$ with $(p+1,i-k,N+1)$, writing primes for the latter. Then
$$
 n'_{s+1}(i-k)=n_s(i),\qquad M'_{s+1,N+1}=M_{s,N},\qquad
   (J'_{s+1},Q'_{s+1},h'_{s+1})=(J_s,Q_s,h_s).                    \tag{7}
$$
The first two equalities by themselves would be insufficient. On the suffix, **each individual filter**, all centered signs and the actual predictor and column at each paired step agree. The last equality uses the translated weight ramp. The entering and exiting orders at every change agree as well. In particular the common stationary increments agree, since their recursion uses the finer data down to the paired output on the identical torus. Let $m'_0=u'_{g,0}+u'_{f,0}$. It is bounded by a fixed constant by the one-step bounds at the first index in Flow section 3, or by the interval bound there at the fixed $x'_1$. Then the centers of the coupling disks satisfy $c'_{s+1}=c_s-m'_0$.

Take $|y|\le1/8$ real as the primed parameter. Put $t=(\beta'_1-x)/R_x$. With $r_s=x_s/(1+\log x_s)^{30}$, Flow section 5 gives
$$
 \begin{aligned}
 |t|&\le |y|+(|m'_0|+d'_0)/R_x\le1/4,\\
 |\beta'_{s+1}-c_s|&\le r_0/8+(r'_{s+1}-r_0)/4+|m'_0|
                              \le r_s .                            \tag{8}
 \end{aligned}
$$
Here $d'_0$ bounds the first nonstationary correction. Use $r'_{s+1}\le2r_s$, $r'_0=r_0$, and $|m'_0|\le r_0/2$ after delay. In particular the restricted couplings are admissible as a trial in the unprimed disks.

We show that this trial is the solution at $t$. Start at the common physical coefficient $\beta'_{N+1}-2\kappa_w$. At a paired step with all finer couplings and waves identified, integrate out the previous repair tags. For a common trial wave the output ket is identical, by the raw-tree prescription and (7). Changes of indicator tests and estimates can alter the representation of this ket. They cannot change the actual density. Near identity, with no terminal flags, the projected two-excitation reading is computed from the full paired-line polynomial [Readings (2)](../overlap_occupied_readings_dec24.md), and is therefore the same at the same wave. The two uniqueness disks of Flow (8) have radii in ratio strictly between $1/2$ and $2$, by $x'_{s+1}=x_s+\ell$ and the same ratio and slot weight. The fixed point has modulus at most a quarter of the corresponding radius. Both roots therefore lie inside both uniqueness half disks, so are equal. The scalar test near identity now gives the same output coupling by the common stationary subtractions and the common denominators at $Q_s$. This proves the induction from the fine end. Apply uniqueness in Flow to the whole restricted vector using (8). The physically defined Ward probe did not have to be moved between physical length units.

The original partition functions agree at these two arguments. The paired-line logarithm at identity equals $u_0$ plus the remaining scalar regular row and the common stationary terms. Hence
$$
        |u_0-u'_1|\le V_0(w_0+w'_1)/1000,\qquad
        |u'_1-u'_0|\le C'_{j_0}(1+\log(x+\ell)) V_0/L_*^4 .
$$
These follow from Flow (9) at the corresponding levels. Thus for a fixed $\eta$,
$$
        D^{[p]}_{i,N}(t)\ge e^{-\eta V_0}D^{[p+1]}_{i-k,N+1}(y)
                       \qquad(|t|\le1/4).                           \tag{9}
$$
Only adjacent nominal scales have been compared. Iterating the parameter shift directly would allow it to leave the fitting interval.

To stay on one interval put $\theta=1-\log4/\log7>L_*^{-4}$ and choose $A\ge A_0$ with $\theta(M+A)>M+\eta+A/L_*^4$. If the maximum bound in (2) fails at $(p,i,N)$, apply the three-lines theorem to $D^{[p]}_{i,N}((e^\zeta+e^{-\zeta})/16)$ for $0\le\operatorname{Re}\zeta\le\log7$. The left edge is in the real test interval, the whole strip maps into the unit disk and the strips through $\log4$ cover the real interval $[-1/4,1/4]$. Thus the modulus on the latter is at most $\exp((M-\theta(M+A))V_0)$. Use (9) at the maximizing $y$ of the smaller volume $V_0/L_*^4$ to contradict the induction hypothesis. Starting at (6) proves (2) simultaneously for every $p$, in particular the desired $p=0$.

## 5. A tail bound and common choices

The following strengthens the integrable logarithm of Target. Set $a=M+A>0$, $c=\log(3/2)$, $\lambda=c/(2a)$. For one function $D$ in (2), write $V=V_0$ and choose a maximizing real point $y$. In the disk of radius $r=3/4$ about $y$ divide out the roots $\alpha$ in the closed radius $1/2$ disk with multiplicities by
$$
      B_\alpha(z)=\frac{r(z-\alpha)}
                          {r^2-\overline{(\alpha-y)}(z-y)} .
$$
Denote the quotient by $F$. Since $|B_\alpha|=1$ on the outer circle, $|F|\le e^{M V}$. At $y$ each factor has modulus at most $2/3$. Hence $q c+ M V-\log|F(y)|\le a V$ for $q$ roots. Apply Harnack to $M V-\log|F|$ on the radius $1/2$ disk. Its ratio bound on the real test interval is three. Since $|B_\alpha(t)|^{-1}\le2/|t-\operatorname{Re}\alpha|$, one gets
$$
        E(t)\le3a+\frac1V\sum_{\alpha}
                               \log\frac{2}{|t-\operatorname{Re}\alpha|}.
$$
If $q>0$, bound the exponential of the average by the average of the exponentials. Now $\lambda q/V\le1/2$ and $\int_0^{1/8}|t-b|^{-1/2}dt\le1$ for any real $b$. This proves (3) with $K=12 e^{3a\lambda}$, also when $q=0$. The argument permits isolated real zeros of a limit by assigning infinite deficit there. For instance at almost every $t$, simultaneously for **all** $i,N$,
$$
 E_{i,N}(t)\le C(t)+2\lambda^{-1}\log((i+1)(N+1)).
                                                                    \tag{10}
$$
Indeed the series of $e^{\lambda E_{i,N}}/((i+1)^2(N+1)^2)$ is integrable. This elementary all-depth statement has a logarithmic loss, unlike (4).

For the loss-free selection take any prescribed increasing sequence of depths. By (2) and normal family compactness take a single subsequence on which every fixed $i$ has a limit $D_i$ uniformly on $|z|\le9/10$. They are nonzero as functions by the real maximum test. Include countably many prescribed models in this diagonal extraction if desired. Bound (3) passes by Fatou for each $i$. Remove the countably many real roots and the exceptional sets of the nonconstant analytic fits in [the Ward calculation](simple_ward.md). For models indexed by $b\ge1$ form at each $i$ the sum
$$
       W_i(t)=\sum_b 2^{-b} K_b^{-1} \exp(\lambda_b E_{b,i}(t)) .
$$
Here the deficits use the limiting functions. For a single model take just its term. The integral in uniform probability on the interval is at most one. On any prescribed sequence of exponents $\liminf W_i(t)$ is therefore finite almost everywhere. The **same** subsequence of periods bounds each individual deficit, with its own constant. Take countable intersections if several input sequences are specified. For any finite set of models and each retained period, uniform convergence of the functions gives the first line of (4) after the maximum of their depth onsets, absorbing a factor two. For a countable collection onsets may depend on the model. At a skipped fixed period use $D_i(t)>0$. The second line of (4) follows by summing Flow (9) with $V_a/V_s=M_{a,s}^{-4}$. In particular the sum is at most $C(1+\log\log x_s)^{1/10}(1+\log x_s)$ by delay and the geometric ratios. This proves the selection with the original target interval and the stated fixed-level bound by (5).

## 6. Compact transfer on the whole exterior space

At fixed $s,i$ all link and tag reference spaces have finite measure and there are finitely many fermion coordinates. Use the real fitted history. For the single step $s+1\to s$ the scalar convolution weights have row sum one and column sum $L_{s+1}^{-4}$, since the first centered box is uniform in residue classes and further convolution preserves that property. The spin signs and adjoint parallel transports have norm one, so Schur's bound for the rectangular column with the wave is $2L_{s+1}^{-1/2}<1$, taking the ratios large. Its substitution on the full exterior algebra has norm one, including the vacuum. This computation holds pointwise in the instructions.

The coarse gauge density relative to Haar is at most $\exp(8\kappa\,\beta_{s+1}V_s)$ with the fixed positive noise stiffness $\kappa$ at that step, since the price is in $[0,2]$ per bond. Discrete likelihoods are bounded by their finite list sizes. The two parameters $\beta_{s+1}$ and the wave are bounded at a fixed level by Flow, so take a further diagonal subsequence on which they converge. At held arguments the finite matrix kernel of the exact transfer then converges pointwise, also on instruction ties since the test rules are fixed. The bound gives convergence in the square integral of its Hilbert–Schmidt norm. Truncate by rectangle simple functions to see compactness of the limiting operator on $L^2$. These are kernels on the full ket, with no width-dependent projector in the transfer.

By (4)–(5) the input densities one level above any fixed level are uniformly bounded in $L^2$. Applying this norm-convergent family with compact limit proves precompactness of the outputs, including the physical division. Extract simultaneously for all fixed levels and periods. Strong $L^2$ gives $L^1$. On the finite history below a held level the change from the held-density difference is bounded by its $L^1$ norm by the normalized likelihoods and the exterior contraction. For the variation of the lower likelihoods and substitutions use pointwise convergence and dominated convergence against the integrable limiting density. This proves the claimed convergence on a whole finite history. The same reasoning applies to additional countably many input families **once** their divided square bounds are available.

For products of finitely many independent simple factors, choose the largest required ratio, weight and delay lower bounds at every order before placement. Use the same spacings and the simultaneous selection in section 5. Original vacua, scalar compensations and empty marginals factor, exterior density products use graded tensor order, and the $L^1$ convergence follows by telescoping with the bounded norms. This is the product action with one fitted coupling per factor. Central quotients need a separate flux analysis as in [Products](products.md).

[check_vacuum.py](check_vacuum.py) checks the schedule alignment, the scalar inequalities and examples of the analytic selection. No program establishes the input integration estimates.
