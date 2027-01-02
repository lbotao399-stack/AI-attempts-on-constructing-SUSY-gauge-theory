# Removing the extensive scalar

## A common positive reference

First work on a simply connected simple copy with the actual
[fitted schedule](fit.md), and put $V_s=n_s^4$. Use
$R_x=x/(8Z(x)^{30})$ for the radius of terminal changes.
For $|z|<1$ set

$$
 \beta_0=x+R_x z,\qquad
 D_{i,N}(z)=e^{-u_0}\mathcal Z,\qquad
 \mathcal Z=\int\langle\Omega_+,\mathcal H_s\rangle .
$$

Here $\mathcal Z$ includes the original collar and Wilson constants.
The equality at any level follows by the exact bra and gauge
substitution. The scalar $u_s$ is recomputed on the actual common
field at that level. At fixed choices, in the Hilbert norm of
all ket coefficients and essential supremum on links and
instructions,

$$
 \|e^{-u_s}\mathcal H_s\|_\infty
       \le \exp[C'_{J_s}(1+x_s)V_s],\qquad
 \sup_{|z|<1}|D_{i,N}(z)|\le e^{M V_0}.
$$

Indeed the price is bounded on compact links, the stationary
path sums cost a fixed amount per site, and exponentiating
the anchored regular and packing hit sums majorizes the remaining
exterior products. The site creators and removals have operator
norm at most one after projection. The finite choice likelihoods
cost at most their list sizes relative to uniform reference.
Holomorphy follows from the fixed-domain series in [the step](step.md).
For real parameters the empty marginal after the instruction
integrals is nonnegative by the original Pfaffian and normalized
probability transitions. No sign is ascribed to the separate
packing entries. The microscopic empty integral is strictly
positive.

Use the identical-suffix comparison of
[the increasing vacuum proof §§2–5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a77ff35846616ae7c7b52d796c7dac6aab4981ad/n1/research/overlap_adjoint_20261205/compact_bv_sqcd_20261228/simple_vacuum.md).
Write $R_*=3^k$ for the initial ratio and include schedules
with $p\ge0$ additional initial steps of that ratio. Shift
all other steps, weights including the ramps, and thresholds
for changing order, by $p$. Use identical first-index choices
at terminal and interior steps, including $Q_s=n_0$,
repair caps and all actual column arguments. More precisely
freeze the cell tilings as functions of the side, the
instruction law, choice between minimizing and sampled trees,
net tie breaks, geometry, replication tolerance and clip $d_0$
in [the common field](frame.md) at each index and its neighbors.
At an endpoint take the minimum including a fictitious equal
lower neighbor. In particular all unshifted level-zero choices
are the interior first-index choices. The widths $b_s$,
small-field tests $t_s$, positions of analysis cuts and
the forced-term decomposition are used only to **represent**
the integral. None of them enters the predictor, column
$S(F)$ or probability law of the actual transitions. At
the same trial coefficient the noise stiffness and normalized
likelihood are identical. The estimates hold for
the entire comparison class. The paired nominal values increase
by $B_g\log R_*$ when one step is added. All lower thresholds
are then easier, and the new initial stretch has the original
level-independent bounds by the stationary recovery and step.
Cutoffs inside this stretch are allowed.

## Small boxes without a microscopic volume loss

Take $i<k$, $n=n_0 3^i\le3 R_* x^{1/8}$.
On the antiperiodic mesh the free terminal projection onto
plus, restricted to the occupied range, has singular values
at least $c |p|$ by the [projection formula](history.md).
In particular $|p|\ge2\pi/n$ and the graph $X$ over plus
has two bounded site costs. For a coordinate vector $v$,

$$
 \|Xv\|^2+\|X^*v\|^2
 \le C n^{-4}\!\sum_{\substack{p\\\mathrm{spin\ mesh}}}|p|^{-2}
 \le C' .
$$

The number of momenta in a shell of radius $r$ is at most
$C(nr)^4$. The same count bounds $n^{-4}$ times the sum of
$|\log(c|p|)|$ by a constant independent of the side.
Thus the free paired determinant is at least $e^{-C V_0}$
by the shell sum. This avoids using the smallest singular
value for every occupied orbital.

Restrict only the **terminal** links to chord below $x^{-1}$.
All tests pass. By the differentiated paths the projection
changes by at most $C/x$ in both sums. Its restriction from
the free range onto the new one is an isomorphism. Taking the
polar isometry on this restriction changes the plus matrix by
at most $C'/x$ in operator norm by the convergent inverse-square-root
series. This is smaller than half its least singular value.
Each singular value remains at least half its free value by the
min-max principle. The real paired determinant is still at least
$e^{-C' V_0}$. The inverse identity bounds the graph change by
$C n^2/x$, so both site costs stay bounded. They remain bounded
on projected site slots by the projection sums.

As in [the small-box estimate (4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_division_small_dec24.md)
conjugate the excitation exponential by the exterior graph
$1+X$ with inverse $1-X$ on single vectors. The new creator
and remover costs are bounded by these two site estimates.
Include that fixed bound in $h_0$ before delay. The regular
and graph exponentials change the relative pairing by at most

$$
 \exp\{V_0(w_0+C/x)\}-1\le1/2 .
$$

Here $V_0\le C_{R_*}x^{1/2}$ and $w_0\le S_x/x$.
The graph difference uses its vanishing at identity. The
real scalar weight besides $e^{u_0}$ is bounded below by
$e^{-M V_0}$ on the chart and the Haar probability is at least
$(c_0 x^{-d})^{4V_0}$ by exponential coordinates. Keeping the
nonnegative complementary marginal gives
$D^{[p]}_{i,N}(t)\ge e^{-A_0 V_0}$ for real $|t|<1$
and every $p,N$, with $A_0$ independent of them.

## Period induction at identical fine links

For $i\ge k$ compare $(p,i,N)$ with $(p+1,i-k,N+1)$ denoted
by primes. Then

$$
 n'_{s+1}=n_s,\quad M'_{s+1,N+1}=M_{s,N},\quad
 (J'_{s+1},Q'_{s+1},h'_{s+1})=(J_s,Q_s,h_s).
$$

The suffix agrees filter by filter, including the two sides
of each order change. The same stationary recursion from the
bare germ gives $c'_{s+1}=c_s-u'_{g,0}-u'_{f,0}$.
The last two increments are bounded at fixed first order.
For real $|y|\le1/8$ in the primed family take
$t=(\beta'_1-x)/R_x$. By the trial radii and the step,

$$
 |t|\le |y|+\frac{|u'_{g,0}+u'_{f,0}|+d'_0}{R_x}\le1/4,\qquad
 |\beta'_{s+1}-c_s|\le r_0/8+(r'_{s+1}-r_0)/4+
                             |u'_{g,0}+u'_{f,0}|\le r_s .
$$

Use $r'_{s+1}\le2r_s$ and increase $x$ for the fixed first
increment. The restricted primed solution is the unprimed
fit at $t$. For the proof start at the same top Wilson
coefficient. At each paired step on the same finer data
the raw gauge and column substitutions at a common trial wave
give exactly the same ket after integrating the finer tags with the
common determining records. In fact the raw pullback at
a fixed current instruction depends on its current repair
and the finer link variables, and the marked comparison
operations have not yet been inserted.
Real comparison thresholds may change its representation,
but they are absent from these actual substitutions. The
projected line and its wave ratio near the identity therefore
agree. The two uniqueness disk radii have ratio between $1/2$
and 2 and each root lies in its inner quarter by [the wave
contraction](fit.md). Thus the roots agree. The gauge Hessian
with the same stationary subtractions gives the same outgoing
coefficient. Continue down the common suffix and use uniqueness
of the simultaneous solution. The physical length unit of
a mass probe was never shifted in this argument.

Consequently $\mathcal Z$ is identical at the two arguments.
Compare the scalar lines at identity. The residuals cost at
most $V_0(w_0+w'_1)/1000$, so
$|u_0-u'_1|\le V_0(w_0+w'_1)/1000$. The cost
$|u'_1-u'_0|$ is at most
$C'_{J_0}(1+\log(x+B_g\log R_*))V_0/R_*^4$.
For a fixed $\eta$ this gives

$$
 D^{[p]}_{i,N}(t)\ge e^{-\eta V_0}D^{[p+1]}_{i-k,N+1}(y).
$$

Set $\theta=1-\log 4/\log 7>R_*^{-4}$ and choose
$A\ge A_0$ with $\theta(M+A)>M+\eta+A/R_*^4$.
If the maximum of $D^{[p]}_{i,N}$ on the real interval
$[-1/8,1/8]$ were less than $e^{-A V_0}$, apply the three-lines
inequality to $D^{[p]}_{i,N}((e^\zeta+e^{-\zeta})/16)$ on
$0\le\operatorname{Re}\zeta\le\log 7$. The left edge lies
in that interval. The strip maps into the unit disk and the
real values through $\log4$ cover $[-1/4,1/4]$ with the two
imaginary shifts zero and $\pi$. Hence the modulus there is
at most $e^{(M-\theta(M+A))V_0}$. Taking a maximizing $y$
at the smaller volume contradicts the preceding comparison.
Induction from the first boxes proves the maximum lower bound
for all $p,i,N$ without cumulating shifts of the terminal parameter.

## Selection at every stop

For a function $D=D_{i,N}$ let
$E(t)=M-V_0^{-1}\log|D(t)|$ on $0<t<1/8$. Choose the
maximizing real point $y$ above. In the disk of radius $r=3/4$
about $y$ remove all zeros $\alpha$ of distance at most $1/2$
with their multiplicities by the factors

$$
 B_\alpha(z)=
 \frac{r(z-\alpha)}{r^2-\overline{(\alpha-y)}(z-y)} .
$$

On the outer circle the factors have modulus one. The quotient
$F$ therefore has modulus at most $e^{M V_0}$. At $y$ each
factor has modulus at most $2/3$. If there are $q$ zeros,
$q\log(3/2)+M V_0-\log|F(y)|\le(M+A)V_0$.
For $|t-y|\le1/4$ the Harnack factor on the half-radius
disk is at most three. Use
$|B_\alpha(t)|^{-1}\le2/|t-\operatorname{Re}\alpha|$. Thus

$$
\begin{aligned}
 E(t)&\le3(M+A)+V_0^{-1}
 \sum_{\substack{\alpha\\\mathrm{removed\ zeros}}}
      \log\frac2{|t-\operatorname{Re}\alpha|},\\
 8\int_0^{1/8}e^{\lambda E(t)}dt
 &\le12 e^{3\lambda(M+A)},\qquad
 \lambda=\frac{\log(3/2)}{2(M+A)} .
\end{aligned}
$$

For $q>0$ use convexity of the exponential on the average over
zeros and $\lambda q/V_0\le1/2$. The integral of
$|t-b|^{-1/2}$ over this interval is at most one for all real
$b$. The case $q=0$ uses only Harnack. These estimates use
the actual $u_0$, including its holomorphic dependence.

Take any prescribed depth sequence tending to infinity.
Normal-family compactness and a diagonal subsequence give
locally uniform limits on the disk at every fixed period for
all simple types. They are nonzero as functions by the maximum
bound. Delete the countably many real roots, and pass the integral
inequality to the limits by Fatou. On any specified increasing
sequence of periods take the sum of the finitely many limiting
exponentials on the product of target intervals. A second use of
Fatou gives finite lower limit almost everywhere. The same is
true along the common diagonal target by integrating each summand
on that interval. At such parameters take one increasing sequence
of periods bounding the sum. At each selected period increase
its depth onset to absorb a factor two from convergence. Writing
$H_s=M_{0,s}$ here for the total dilation, one obtains

$$
\begin{aligned}
 e^{-u_0}\mathcal Z&\ge e^{-C_* V_0},\\
 -V_s^{-1}\log(e^{-u_s}\mathcal Z)
 &\le C_* H_s^{-4}+
 \sum_{\substack{0\le t<s\\\mathrm{steps}}}
 C'_{J_{t+1}}(1+\log x_{t+1})M_{t,s}^{-4}.
\end{aligned}
$$

The sum is bounded by $C(1+\log\log x_s)^{1/10}(1+\log x_s)$
since the ratios are at least three. The second estimate follows
by subtracting the total scalars of [the fit](fit.md), counting
$V_t/V_s=M_{t,s}^{-4}$ once. For each omitted fixed period a
period-dependent $C_*$ follows from the nonzero limit there.
Any subsequent restriction of the common depths preserves the
inequalities past these onsets. If another selection uses a
summable estimate in the target variable, impose it on the
period sequence **before** the second Fatou argument. Uniformity
is in the selected periods and their depth tails. No exchange of
the two limits is made.

## Compactness of a fixed retained level

At a fixed period and level the previous bounds control the
divided density in $L^\infty$ on the finite-dimensional ket
and the probability reference for all link and instruction
arguments. The centered box probabilities have row sum one
and column sum $R^{-4}$ by the first box modulo $R$.
The wave factor is bounded by two. Thus the Schur bound for
the actual column with amplitude $R^{3/2}$ is $2R^{-1/2}<1$.
The substitution on its exterior powers is contractive including
the unit term. The gauge kernel against coarse Haar is bounded
by $\exp(8\kappa_{\rm noise}\beta_{s+1}V_s)$ since the price
is in $[0,2]$, with the chosen noise stiffness
$\kappa_{\rm noise}$. Discrete choices have finite list sizes.

Extract convergence of each fixed level's wave and coupling.
At these fixed arguments the actual matrix kernel converges
also on ties since the predicates of the physical substitution
are fixed. This kernel uses no occupied inverse or finer-width
reference projector. Dominated convergence gives convergence
in Hilbert–Schmidt norm. The limit is compact by rectangle
simple-function approximation. Bounded $L^2$ inputs one level
higher therefore give precompact $L^2$ outputs here, also in
$L^1$. Variation of the finite history below is bounded by the
held $L^1$ difference plus the convergence of the lower kernels
against the limiting density. Use the same subsequence for
each fixed level and period. The calculation also applies to
any family with the requisite divided square bound and a
mark-free last transfer. It does not turn the fixed-period
bound into a uniform local bound under volume removal.
