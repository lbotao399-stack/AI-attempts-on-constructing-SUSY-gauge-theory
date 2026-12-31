# The ratio measured on the real window

Work at a finite cutoff first. Write $X$ for the [selection model](../overlap_energy_selection_20261231/SlopeSelection), $V_i$ for its volume, $B(x)=\Re b_{i,N}(x)$, and $q$ for the real quotient of the two original finite partitions as a function of the bare coupling. The scalar normalization is common. On the real window $I=[l,h]$,

$$
 r_N(x)=q(B(x))=\Re F_{P,i,N}(x)/\Re F_{i,N}(x).
$$

The real denominator is strictly positive. At the physical argument, [finite smoothness](RealSlopes/Finite.lean) follows by restricting the two holomorphic finite partition functions in the **bare** variable to the real line and applying the quotient rule. This supplies the smoothness field of [RealData](RealSlopes/Data.lean). No differentiability in the fitted displacement is needed for the bare coupling. Holomorphy of the two normalized functions in the displacement is a separate premise.

## 1. A bounded multiplier, including at critical points

The original family's real rate gives $0<a\le b$ with

$$
 a(y-x)\le B(y)-B(x)\le b(y-x), \qquad l\le x\le y\le h.
$$

Fix any interior $x$. Take a positive sequence tending to zero and a subsequence along which the right secants of $B$ tend to $v\in[a,b]$. The displacement in $B$ is positive and tends to zero. The difference quotient of $q\circ B$ splits into the product of the corresponding difference quotient of $q$ and the secant of $B$. The product has a limit on the whole sequence because $r_N$ is locally a quotient of real restrictions of holomorphic functions. Thus $r_N'(x)=q'(B(x))v$. This argument [also covers](RealSlopes/Secants.lean) $q'(B(x))=0$ without dividing by it.

Write $E_N$ for the physical energy, with the original factor $-3/(4\pi^2 V_i)$ multiplying the logarithmic derivative of $q$ in the bare variable. Then

$$
 p_N(x)=-\frac{3}{4\pi^2 V_i}\frac{r_N'(x)}{r_N(x)}
       =v E_N(x).
$$

[Band](RealSlopes/Band.lean) uses the totalized logarithmic derivative in Lean. At every point used for the limiting computation the finite ratios are eventually positive. We will integrate functions of $p_N$ and of its limit. We need no measurable choice of $v$.

## 2. What converges before the coupling is chosen

Take the [common compact convergence subsequence](RealSlopes/Pair.lean) of the two normalized functions on all periods, with limits $D_i,P_i$. The uniform upper estimate, the vacuum witness and the retained magnetic lower estimate keep both limit functions nonzero as analytic functions. The exceptional real zero sets over all periods form a null set. On the remaining interior points, [Values](RealSlopes/Values.lean) and [Reading](RealSlopes/Reading.lean) give

$$
 \Re F_{i,N}\to e^{-V_i H_i},\qquad
 r_N \to r_i=P_i/D_i\in(0,1],\qquad
 p_N\to p_i=-\frac{3}{4\pi^2 V_i}\frac{(P_i/D_i)'}{P_i/D_i}.
$$

The upper bound $1$ uses the limiting twist estimate. In particular it is not imposed at every finite cutoff. The deficit $H_i$ has the uniform [exponential integral bound](RealSlopes/Moments.lean) of the normalized vacuum.

At any **one** such point, [compactness in the countable product](RealSlopes/Diagonal.lean) lets us pass to a further cutoff sequence for which all multiplier coordinates converge, with limits $v_i\in[a,b]$. The actual energies then converge to $p_i/v_i$ at every period. This is a pointwise existence argument. It can be used in the sign estimate without changing the analytic limits already fixed on the window.

## 3. Moving from the negative to the positive part

Use the [offset of #2368](../overlap_energy_selection_20261231/SlopeSelection/Blend.lean),
$\tau=(1+Ki+kN)^{-1}$. Here $k$ is the step in the selection model. It is one after restriction to multiples of the physical step $\ell K$. The depth is

$$
 V_i^{-1}\log\frac{r_N+\tau+1}{r_N+\tau}.
$$

The two blends $F_P+\alpha F$ have a common upper bound after normalization for $0<\alpha\le 2$, with a lower witness at the magnetic point because the real summands are nonnegative. [Uniform](RealSlopes/Uniform.lean) proves the envelope for all these blends. At positive $r_N$, [Speed](RealSlopes/Speed.lean) identifies the depth derivative and its limit,

$$
 \frac{4\pi^2}{3}\frac{r_N p_N}{(r_N+\tau+1)(r_N+\tau)}
 \longrightarrow u_i=\frac{4\pi^2}{3}\frac{p_i}{1+r_i}.
$$

Thus the coefficient multiplying $p_i$ lies in $[2\pi^2/3,4\pi^2/3]$. For bounded $H_i$, the original sign estimate applied to the further cutoff sequence controls the negative part of $p_i/v_i$. The uniform upper bound on $v_i$ converts it to a bound for the negative part of $u_i$. The complement is charged to the exponential moment of $H_i$, with the integrand clipped to $[0,1]$. [Sign](RealSlopes/Sign.lean) yields a vanishing integral of the clipped negative part uniformly over admissible analytic limits.

[Shift](RealSlopes/Shift.lean) constructs the order-preserving real comparison maps. At matched couplings the microscopic ratio is the same and $Ki+kN$ is unchanged by the replacement $(i+k,N)\mapsto(i,N+K)$. The depth times volume therefore agrees exactly. [Transfer](RealSlopes/Transfer.lean) applies the resulting contractions, the uniform depth estimates and the real map bounds to the finite readings. [Both](RealSlopes/Both.lean) and [Mean](RealSlopes/Mean.lean) pass to the limits using bounded clipped functions. On the common interior interval $[l+C_1,h-C_1]$ the integral of $\min(1,|u_i|)$ tends to zero.

## 4. The common choice and its use

[Common](RealSlopes/Common.lean) takes a period subsequence in measure, giving almost everywhere convergence to zero on this interval. The lower bound on the coefficient and $v_i\ge a$ force the physical energy to tend to zero there on the additional pointwise cutoff subsequence. The moment bound permits a further period subsequence with bounded deficit.

In [Choice](RealSlopes/Choice.lean), intersect this full-measure set with every prescribed full-measure test and choose one $x$. Use its single cutoff subsequence for all periods and the indicated further period subsequence. [Model](RealSlopes/Model.lean) uses the #2545 completion of finitely many exceptional cutoffs in each row. Strictly increasing cutoff sequences leave every such finite set. The transfer back by [FirstPeriod](../overlap_first_period_20261231/FirstPeriod) gives the original energy choice and lower bound with the original subtraction, before the subsequent programme hypotheses are used.

## 5. A strict separation at the level of supplied disk data

Let $Z_P$ be the original finite zero-mass magnetic vacuum. For every allowed geometry and every real $\beta$,

$$
 2\Re Z_P(\beta)<\Re Z_P(\beta+h)+\Re Z_P(\beta-h),\qquad h>0 .
$$

Indeed, with the microscopic [plaquette sum](RealSlopes/Density.lean) $S(U)$, the [integrand increment](RealSlopes/Second.lean) is exactly

$$
 \frac{(e^{hS(U)}-1)^2}{e^{hS(U)}}\,\Re w_\beta(U).
$$

The finite weight is nonnegative by [#2528](../overlap_magnetic_vacuum_20261231). At the identity configuration that weight is positive and the magnetic lift has positive plaquette sum. Continuity and full support of product Haar measure give the [strict integrated inequality](RealSlopes/Convex.lean).

Starting from any instance of Five, choose a real $t$ whose magnetic partition differs from that at the left endpoint in row and cutoff zero. Change only the bare coupling at **nonreal** arguments to $t$. [Bare](RealSlopes/Bare.lean) preserves Five and violates the old complex coupling condition by discontinuity. If the old formulas held for any $W$, the continuous product $F_P\exp W$ would equal the magnetic partition evaluated at this modified coupling. Approaching the left endpoint vertically inside the disk forces equality of the two different magnetic values, a [contradiction](RealSlopes/Separation.lean).

This separates the predicates on the given disk data. It leaves open whether the same real trajectory has some other admissible extension. In particular this example gives no obstruction to the old estimates on a particular RG extension.
