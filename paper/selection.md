# Can we divide by the vacuum integral at one coupling?

[Step 14](main.tex#L258) · [Step 15](main.tex#L262) · [November §123](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=995) · [Lean checks](verification.md#the-november-analytic-lemmas)

At period $i$ and ultraviolet depth $k$, write $D_{ik}$ for the
integral after removing the field-independent factor from the density.
Its argument is the displacement of the prescribed inverse coupling,
in units of $r_0/8$ from the [finite tuning problem](tuning.md).
Let $V_i>0$ be the number of gauge sites at scale zero. The desired
denominator bound has a finite cost **per site**.

Suppose that for each $i$, eventually in $k$, $D_{ik}$ is holomorphic
on the unit disk and satisfies (123.2). In the notation of
[the original proof](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Analysis/Pivot.lean#L73)
the two rates are $M$ and $a$, independent of period and depth,

$$
 |D_{ik}(z)|\le e^{MV_i}\quad (|z|<1),\qquad
 |D_{ik}(y)|\ge e^{aV_i}\quad\text{for some real }|y|\le1/8 .
$$

The real point may depend on both indices. We seek **one** real
argument and a sequence of periods on which division costs at most
an exponential in $V_i$. For example, if $m$ identical insertions have
an unnormalized bound $e^{CV_i}$ and the denominator is at least
$e^{-AV_i}$, a reflection estimate taking the $m$th root costs
$e^{(C+A)V_i/m}$. It is essential that the number of copies grows
at least linearly in $V_i$.

## First choose the depths

On the closed disk of radius $9/10$, Cauchy's estimate on circles
of radius $1/20$ gives $|D_{ik}'|\le20e^{MV_i}$. For each fixed
period the functions are bounded and equicontinuous. Compactness
and diagonal extraction over the periods give one increasing
sequence $\phi$ of depths with uniform limit $D_i$ on this disk.
The limit is holomorphic in the interior.

Along a further subsequence for this period the real witness points
converge to a point $y_i$ of the same interval. Uniform convergence
and continuity give $|D_i(y_i)|\ge e^{aV_i}$. This last extraction
[only proves a property of the limit](../formal/overlay/Paper/VolumeSelection.lean#L99).
It leaves the original sequence $\phi$ available for every period.

## From the logarithm to an exponential moment

For $0<t\le1/8$ the normalized deficit of the vacuum integral is

$$
 H_i(t)=M-\frac{\log|D_i(t)|}{V_i}\ge0 .
$$

The zeros are isolated because $D_i(y_i)\ne0$. All integral
bounds ignore this null set. The measure is ordinary Lebesgue
measure on $(0,1/8]$, of mass $1/8$. [Equation (123.7)](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=1001)
and its [Lean proof](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Analysis/LogSlit.lean#L196-L211)
give

$$
 \int_0^{1/8} H_i(t)\,dt
 \le 4\left(\frac{M-a}{\log(3/2)}+\frac1{V_i}\right).
$$

The [vacuum argument](notes/vacuum-selection.tex) uses an exponential
moment. A first moment alone would allow $H_i=i$ on an interval of
length $1/(8i)$ and zero elsewhere. Then the integral of $H_i$ is
$1/8$, while that of $e^{\eta H_i}$ is at least $e^{\eta i}/(8i)$.
The disk bounds give the stronger statement directly. For every
$\eta>0$ satisfying $2\eta(M-a)<\log(3/2)$,

$$
 \boxed{\displaystyle \int_0^{1/8} e^{\eta H_i(t)}\,dt\le4 .}
$$

**Proof.** Suppress the period and write $f=D_i$, $c=y_i$ and $V=V_i$.
Put $s=\log(3/2)$, the minimum gain in the logarithm upon removing a
zero. The disk $|z-c|\le3/4$ lies inside $|z|<9/10$ since
$3/4+1/8=7/8$. For any strict upper bound $A$ on
$MV-\log|f(c)|$ we prove

$$
 \int_0^{1/8}\exp\!\left(\frac{s}{2A}(MV-\log |f(t)|)\right)dt\le4 .
$$

First suppose there are no zeros on $|z-c|\le1/2$.
The deficit $MV-\log|f|$ is nonnegative and harmonic there.
On the circle of radius $1/2$, the Poisson kernel evaluated at
distance $d=|t-c|\le1/4$ from the center satisfies

$$
 \frac{(1/2)^2-d^2}{|z-t|^2}\le\frac{1/2+d}{1/2-d}\le3 .
$$

Its [mean-value formula](../formal/overlay/Paper/DiskDivision.lean#L18-L55)
bounds the deficit at $t$ by $3A$. Thus the exponential is at most
$e^{3s/2}\le9/4$.

Otherwise take a zero $w$ with $|w-c|\le1/2$. Remove one copy by
[setting](../formal/overlay/Paper/DiskDivision.lean#L61)

$$
 g(z)=f(z)\frac{(3/4)^2-\overline{(w-c)}(z-c)}
                   {(3/4)(z-w)} .
$$

The singularity is removable. On the outer circle the factor has
modulus one. The maximum principle preserves the upper bound and

$$
 |g(c)|=|f(c)|\frac{3/4}{|w-c|}\ge\frac32|f(c)| .
$$

The new strict bound is $A-s>0$. Since $|t-c|\le1/4$, the numerator
in the factor has modulus at most $9/16+1/8=11/16$. Consequently

$$
 MV-\log |f(t)|
 \le MV-\log |g(t)|-\log |t-\operatorname{Re}w|.
$$

By convexity, [split the exponential](../formal/overlay/Paper/LogMoment.lean#L19)
with weights $(A-s)/A$ and $s/A$,

$$
\begin{aligned}
 \exp\!\left(\frac{s(MV-\log |f(t)|)}{2A}\right)
 &\le \frac{A-s}{A}
 \exp\!\left(\frac{s(MV-\log |g(t)|)}{2(A-s)}\right)\\
 &\quad+\frac{s}{A}|t-\operatorname{Re}w|^{-1/2}.
\end{aligned}
$$

The last factor has [integral at most four](../formal/overlay/Paper/DiskDivision.lean#L116).
Indeed $|\operatorname{Re}w|\le5/8$ and the interval shifted by
$-\operatorname{Re}w$ lies in $[-1,1]$, where
$\int_{-1}^1 |t|^{-1/2}dt=4$. Both summands therefore preserve
the integral bound with their respective weights. Each removal
decreases $A$ by $s>0$. Induction on $\lceil A/s\rceil$ terminates
even for multiple zeros. Finally
$A=sV/(2\eta)>(M-a)V$ gives the
[claimed moment](../formal/overlay/Paper/LogMoment.lean#L193).

If the measurable energy density $e_i$ satisfies the separate
growth bound $|e_i|\le C e^{\eta H_i/2}$, then
[its square is integrable](../formal/overlay/Paper/LogMoment.lean#L219) and

$$
 \int_0^{1/8} |e_i|^2\,dt\le 4C^2 .
$$

This supplies one input to [the vacuum estimate](../formal/overlay/Paper/Vacuum.lean).
The growth bound and the sign at bounded deficit still need physical proofs.

## One sequence of periods for several families

For a countable list of families label them $j=0,1,\ldots$.
The constants $M_j,a_j,\eta_j$ and the volumes $V_{ji}$ may
differ, with the same real argument and the same depth index.
Apply the depth extraction to the pairs $(j,i)$. The weights in
the following sum have total mass one since
$1/((j+1)(j+2))=1/(j+1)-1/(j+2)$. Tonelli and Fatou give

$$
 \int_0^{1/8}\liminf_{i\to\infty}
 \sum_{\substack{j\ge0\\\text{families}}}
 \frac{e^{\eta_j H_{ji}(t)}}{(j+1)(j+2)}\,dt\le4 .
$$

Thus at almost every $t$ there is a finite $A>0$ strictly above the
lower limit. Choose an increasing sequence $\psi$ of periods on
which the sum is less than $A$. For every family and every selected
period, with $i$ now denoting a selected index,

$$
 \frac{\log |D_{ji}(t)|}{V_{ji}}> M_j-\frac{\log(A(j+1)(j+2))}{\eta_j} .
$$

The inequality is strict. At fixed $j,i$ it holds also for
$D_{ji,\phi(n)}(t)$ for all sufficiently large $n$. The
[simultaneous theorem](../formal/overlay/Paper/VolumeSelection.lean#L172)
has the following order of choices,

$$
 \exists\phi\quad\text{for almost every }t\quad
 \exists\psi,A\quad\forall j,i\quad
 \exists n_0(j,i,t)\quad\forall n\ge n_0(j,i,t).
$$

The cost in the family label grows logarithmically when the rates
are common. Separate applications of Fatou could give disjoint
sets of good periods. To see why the depth threshold matters,
take the constant functions $D_{ik}=1$ for $k\ge i$ and
$D_{ik}=0$ otherwise. At each period the hypotheses hold eventually.
At every finite depth infinitely many periods still have zero denominator.

## What must be supplied by the lattice

1. **The first period.** Equation (123.2) needs a lower bound at
   one point for every sufficiently large depth, with a common
   rate. Positivity at finite depth alone allows $D_{ik}=e^{-V_i^2}$
   at every point, which fails the rate bound as $V_i\to\infty$.
2. **Changing the period.** In [(123.5)](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=1000)
   the smaller volume is $V/S$, where $S=L^4$ for block side $L$.
   With real offset cost $E$ per site, a point attaining
   $e^{-AV/S}$ there gives a value at least $e^{-(E+A/S)V}$
   somewhere in $[-1/4,1/4]$ for the larger box. If every value
   on $[-1/8,1/8]$ were smaller than $e^{-AV}$, (123.6) would
   give a contradictory upper bound $e^{[M-\theta(M+A)]V}$, where
   $\theta=1-\log4/\log7$. The [analytic implication](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Analysis/Ladder.lean)
   uses $M+A\ge0$ and
   $A(\theta-1/S)>M+E-\theta M$. The [strip map](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Analysis/Slit.lean#L73)
   is $(e^\zeta+e^{-\zeta})/16$. The lattice must supply the
   comparison of the two integrals, including their removed constants.
3. **Changing the prescription.** The argument so far varies the
   prescribed coupling with the microscopic prescription held fixed.
   Section 123 then recenters and changes the prescription.
   Bounds for two [coupling histories](tuning.md) alone do not
   compare the integrated numerators. The [sharp and smooth
   weights](gauge-weights.md) also need a separate comparison.

The analytic argument applies to a compensated scalar. The fields in
[Step 15](main.tex#L262) require reflection bounds for repeated
insertions and compactness of the normalized correlations.
