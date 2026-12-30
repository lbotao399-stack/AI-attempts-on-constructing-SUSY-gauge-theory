# The fourth moment suffices with a smaller margin

The main calculation in [Squares](squares.md) uses
$p=32$. Its center-count margin is convenient. A
variant uses only $p=4$ on the other factor of
[Component](component.md). This gives a second
sufficient set of **physical** estimates. We give the
arithmetic and the dependencies explicitly, since the
allowed interval is narrow.

## 1. The interval

Let the Wilson action cap be $a_*$, the real exponent
$\theta$ times the actual input coefficient and the
ordinary moment $p>1$. With $q=p/(p-1)$, the limiting
requirements of the proof are

$$
 a_*<\frac{9\pi^2}{5},\qquad
 \frac{3\theta a_*}{\pi^2}>4,\qquad q\theta<1 .
$$

The first two require $\theta>20/27$. The third then
requires $p>27/7$. Conversely in that range choose
$20/27<\theta<1-1/p$ and a cap sufficiently close to
the first upper bound. Allow sufficiently small
positive margins in the coupling, covariance and log
moment estimates by strictness. Thus **four is the least
integer moment for this particular argument**. The
restriction concerns this use of Hölder, the center
count and the cubical constant. It is no lower bound
on the statistical moments needed by other methods.

## 2. A numerical choice with strict inequalities

Use $\theta=149/200$, $p=4$ and take
$$
 a_*=\frac{71}{4},\qquad
 A=\frac{71}{4}+\frac1{200}<\frac{9\pi^2}{5}.
$$
For the upper comparison it suffices that $\pi>3.141$.
Fix all clipping and compactness tolerances for this
particular slack. On the short interval use
$\beta_i\ge(499/500)\beta_*$ and require the operator
norm in (35) at most $501/500$. As elsewhere $\beta_*$
denotes the coefficient at observation, using $z_W$
for the bare observation. Thus
$$
 \gamma\le\frac{149/200}{499/500}<\frac{747}{1000},
 \qquad
 \frac43\frac{747}{1000}\frac{501}{500}
   =\frac{124749}{125000}<\frac{499}{500}.
$$
In particular all the pointwise lower bounds (31) with
the same seed fractions hold, since $\gamma<15/16$.
In (36) use the larger fixed factor
$500^{\operatorname{rank}/(2q)}$. The rank remains at
most $C_L M_0$. Use $p=4$ throughout the other-factor
estimate, keeping its score, density ratios and tail
probability on the common actual marginal. The
fixed logarithmic cost per rank still meets [the
schedule](schedule.md). The initial residual has
$1-\theta=51/200$ left. This increases its gain.
All changes are in the bound. The program, real
measure and ordinary labels are the same.

Use $x=\log(1/a_j)$ for the count. The true coefficient
at each test, including the coefficient of a noise
draw charged to the output mesh, is at least
$(303/1000)x$ eventually, since $3/\pi^2>303/1000$.
Require the log moment at most $x/1000$, again
eventually. For noise take the same fixed exponent
budget as in [Probability](probability.md). For the
full clipped cost one test at $a_*$ pays both (15)
with $A_0=a_*$ and $K_j=a_*/\min b_f$. For separate
tests increase the linear threshold accordingly.
Before counting centers the exponent available in
units of $x$ is at least

$$
 \frac{149}{200}\frac{71}{4}\frac{303}{1000}
      -\frac1{1000}=4.00579625>4+\frac1{200}.
$$

Use $\sigma=1/200$ in the summation over levels.
Choose the fixed lower level for this smaller
exponent. Everything from the half-probability window
through the [sector bounds](sectors.md) and [leading
measure](singular.md) goes through unchanged. The
level, index window and final constants can be much
larger. This is a written variant. The concrete Lean
[receipt](TransportRate.lean) is for the original
$9/10$, $16$ and $1/4$.

## 3. Relation to the sparse-roster calculation

The [preselected bare calculation in #2009](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7445fd4b5ff9c0ff2b00c8220c5c748d572021b7/n1/research/post100_actual_physical_source78_20261230/U10/u10-actual-preselected-bare-full-Wilson-arbitrary-sparse-roster-ordinary-pressure-theorem-dec30.md)
uses the same $149/200$. This is a comparison with the
cited commit, now merged. We do not use its conclusion as an input.

That calculation allows arbitrary positions with
cardinality at most $\beta(\log\beta)^{C_0}/S^2$ on
a fixed plateau. The boxes used here can be larger.
In fact even $R^4\asymp\beta/S^{3/2}$ exceeds that
cardinality for every fixed $C_0$ as $S$ eventually
dominates every fixed power of $\log\beta$. A bound
for one sparse roster cannot be multiplied over a
partition of a box under this dependent law. Conversely
our taper argument needs a small enlargement and the
bound on its Lipschitz constant for a prescribed box.
It does not prove the arbitrary sparse-roster theorem.

The distinction in the mechanism matters for the
covariance estimate. Here the whole block of signed
energy rows on a physically specified region, their
selected squares and the negative squares of the mean
are retained in one term. This gives a small commutator
and the covariance of **centered active** variables in
(35), using the original frozen values in $f$. No
extension of the inverse to additional frozen columns,
independent auxiliary source on each physical face or
purported short range for an inverse with vanishing
spectral floor is used. The full real linear price
on a strong face stays in (27). The initial residual
therefore spends the fraction $\theta$ of $E-Q$, as
in [Boundaries](boundaries.md). The physical read
and support estimates needed here are the single-root
ones of [Component](component.md), including the
actual nonzero tests outside the compulsory products.
