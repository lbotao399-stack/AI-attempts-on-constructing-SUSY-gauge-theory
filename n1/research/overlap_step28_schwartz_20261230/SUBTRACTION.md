# When a continuum diagonal subtraction works

[Guide](README.md) · [Chiral pair matrices](PLAQUETTES.md) · [The literal channel](DIAGONAL.md) · [Audit](VERIFY.md)

There is an exact criterion for replacing the finite diagonal contact
by a continuum diagonal measure, including when its coefficient
diverges. This result concerns a **specified** two-point channel and
a **scalar** diagonal subtraction. The channel can be evaluated
directly in the signed lattice theory.

## Statement

Let $a_n>0$ tend to zero and $L_n=N_n a_n\to\infty$. These conditions
can hold eventually. Let $T_n$ be continuous linear functionals on
joint Schwartz space, eventually of the form

\[
 T_n(f)=A_n Q_n(f),\qquad
 Q_n(f)=a_n^4\sum_x f(p_x,p_x),\qquad
 \Delta(f)=\int_{\mathbb R^4} f(y,y)\,dy .
\]

In [the literal calculation](DIAGONAL.md) with $Z_n=z_n 1$ this is
$A_n=z_n^2a_n^4 d_{ik,n}$. The hypotheses on $T_n$ are
[`Exact`](ChargeLimit/ContactDefect.lean). The same file verifies
them for `Protected` trajectories and `Channel` realizations.

For a **given** complex sequence $B_n$, put $V_n=T_n-B_n\Delta$.
The following are equivalent.

1. $V_n(f)$ converges for every joint Schwartz test $f$.
2. $V_n$ converges in the strong dual, uniformly on every bounded
   set of joint Schwartz tests.
3. For some natural numbers $m,j$ and a complex number $b$,
   \[
   |B_n|a_n^m\to0,\qquad |B_n|(2/L_n)^j\to0,\qquad A_n-B_n\to b .
   \]

In this case the limit is $b\Delta$. The two power conditions,
called [`Moderate`](ChargeLimit/ContactModerate.lean) in Lean, allow
different exponents. Each is equivalent to an eventual polynomial
bound in its own variable by increasing the exponent by one if
needed. Pointwise boundedness alone forces these two conditions.
Once they hold, testing convergence on the
[one fixed compact probe](ChargeLimit/CubeProbe.lean) decides the
third condition. No continuity of a putative pointwise limit is
assumed.

See [`Exact.pointwise`, `strong_iff` and `cauchy_iff`](ChargeLimit/ContactClassification.lean).
[`Exact.admits`](ChargeLimit/ContactObstruct.lean) also eliminates
$B_n$ from the existence question. **Some** scalar diagonal
subtraction works exactly when $A_n$ satisfies both power conditions.
Taking $B_n=A_n$ then gives a zero strong limit.

## Necessity

By [Banach–Steinhaus on joint Schwartz space](ChargeLimit/ContactBound.lean),
pointwise boundedness gives $C$ and $q$ such that, simultaneously
for all $n$ and $f$,

\[
  |V_n(f)|\le C\,p_q(f),\qquad
  p_q(f)=\sup_{0\le d,h\le q}\sup_x
     \|x\|^d\,\|D^h f(x)\|.
\]

This is what licenses the next two **moving** tests. Take a
[fixed smooth bump product](ChargeLimit/ContactBlind.lean) $g$ with
$\Delta(g)\ne0$ whose diagonal evaluation vanishes unless
$0<y_0<1$. The indexing here refers to the first coordinate of
`Paper.Space`. Both constructions below have zero lattice sum.

| Test | Continuum trace | Bound on $p_q$ |
|---|---|---|
| $g(x/a_n,y/a_n)$ | $a_n^4\Delta(g)$ | $a_n^{-q} p_q(g)$ for $a_n\le1$ |
| $g(x-L_n e_0,y-L_n e_0)$ | $\Delta(g)$ | $4^q L_n^q p_q(g)$ for $L_n\ge1$ |

The first test misses every integer slice after rescaling. The
second starts beyond the largest represented coordinate. The
proofs of the [mesh](ChargeLimit/ContactBetween.lean) and
[period](ChargeLimit/ContactOutside.lean) statements use the actual
`valMinAbs` representatives. Thus $|B_n|a_n^{q+4}$ and
$|B_n|(2/L_n)^q$ are bounded. Multiplying by one further power gives
the two limits. See
[the inequalities](ChargeLimit/ContactNecessary.lean) and
[`Exact.necessary`](ChargeLimit/ContactModerate.lean).

## Sufficiency with arbitrarily high powers

For order $r$, let $d=\dim X+1$ for $X=(\mathbb R^4)^r$ and
$M=\int_X(1+\|x\|)^{-d}\,dx$. Suppose
$(1+\|x\|)^{d+j}\|D^h g(x)\|\le K$ for $0\le h\le m$.
For $0<a\le1$ the joint sum $Q^{(r)}$ satisfies

\[
 |Q^{(r)}_{N,a}(g)-\int_X g|
 \le c_m(0) K M\,[a^m+(2/(Na))^j].
\]

[The constants](ChargeLimit/FastRate.lean) obey
$c_0(R)=(3+R)^d+1$ and
$c_{m+1}(R)=2c_m(R+2)+(1+R)^{d+j}$, with $R$ a bound on the
translation of the grid.

* [Averaging the displaced grid](ChargeLimit/FastAverage.lean)
  over a half-open cell integrates exactly over the covered region.
  The [missing integral](ChargeLimit/FastMissing.lean) contributes
  the tail. It vanishes once the region covers the support, allowing
  for the displacements in the induction.
* [Differentiate the entire grid sum](ChargeLimit/FastMVT.lean)
  in its displacement. The
  [integral of a directional derivative](ChargeLimit/FastSlope.lean)
  is zero. Therefore the previous order's **error** estimate controls
  the derivative of the sum itself. The displacement is at most $2a$.
  This proves [the induction](ChargeLimit/FastEstimate.lean).
* [The scaled error](ChargeLimit/FastLimits.lean) tends uniformly
  to zero on every bounded test set under the two power conditions.
  For bounded families with common compact support the mesh condition
  alone suffices, including after
  [restriction to the diagonal](ChargeLimit/ContactLocal.lean).

Finally split
$V_n=(A_n-B_n)Q_n+B_n(Q_n-\Delta)$.
The second term goes to zero strongly. The first term can be
tested on the fixed compact probe and converges strongly whenever
its scalar coefficient converges. See
[the split](ChargeLimit/ContactSplit.lean) and
[the finite part](ChargeLimit/ContactFinitePart.lean).

## Two trajectories with different outcomes

**Compatible scales.** [`Protected.engineering`](ChargeLimit/ContactEngineering.lean)
uses $d_{ik,n}\le10^{-6}$. With $i\ne k$ it suffices that
$|z_n|^2a_n^{4+p}$ be bounded and $L_n^{-j}\le a_n$ eventually,
for some natural numbers $p,j$. For example $p=3$ includes the pure
power $|z|=a^{-7/2}$. [`compatible`](ChargeLimit/ContactCompatible.lean)
chooses one protected trajectory with $L_n=a_n^{-1}+o(1)$ for
arbitrary prescribed spacings and couplings tending to their target
limits, before any of these normalizations are specified. This
supplies an allowed family. It does not deduce a physical field
normalization from the dynamics.

**A sharp obstruction.** [`Slow.sharp`](ChargeLimit/ContactSharp.lean)
chooses $a_n=e^{-n}$ and $L_n=n+o(1)$ for any prescribed
$\beta_n\to\infty$. It realizes $A_n=e^n$ in the literal channel
by the graded scalar mixing of [`retune`](ChargeLimit/ContactTune.lean).
With $B_n=A_n$, every compactly supported joint test gives a limit
of zero, yet at least one **fixed Schwartz test** gives unbounded
values. No scalar $B_n$ makes all joint tests Cauchy. All strictly
ordered values in this channel vanish at every step. This example
uses freedom in $Z$ and makes no claim about the other channels or
the normalization chosen by a physical continuum construction.
