# Coupling flow and division by the partition function

This is a mathematical derivation for Step 14. The analytic estimates are isolated in [PriceRates](PriceRates.lean),
including the unweighted path limit and the Wilson shift. The lattice
application is still a draft. The weighted sums for $c>1$, the explicit
rate on operator marks, and compactness below are paper arguments.
The comparison uses the original definitions of [Stage.API](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Stage/API.lean)
and the solution identities in [Stage.Real](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Stage/Real.lean).

## The two boundary conditions

Use the same month, prescription and spine at depth $k$. In particular
the two one-loop moves are identical. Assume both branches satisfy
`Bon` and both solutions satisfy `Solved` with the same anchor.
The sharp branch uses `Actual`. The smooth branch has the two initial
arrays in [PriceCap](PriceCap.lean). In this section the only difference
allowed between branches is their initial arrays. In the notation of
the port put

$$
x_i=\mathrm{hat}(L,x,i),\quad s_i=\mathrm{strip}(x_i),\quad
u_i=\mathrm{dleaf}(L,x_i),\quad D_i=D(x_i).
$$

Let $\beta_i,\beta'_i$ be the real entries of the two solutions and
$Q_i,Q'_i$ their pairs of real interaction arrays. Both $s_i$ and $u_i$
are positive. Set $\delta_i=\beta_i-\beta'_i$ and
$p_i=|\delta_i|/s_i$. By `Bon.anchor`, $p_0=0$.

At the other endpoint require the difference of the arrays to have
`Cost` at most $t u_k$, with $t\ge0$. Each charge costs at most
$u_k/1000$ by `Bon.charged`. Thus `Cost.sub` permits $t=1/500$.
For `Actual`, [Ladder.Bare](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Ladder/Bare.lean)
defines `Branch.unchanged` with zero initial arrays. Then `corr_top`
and `Charged.zero` permit **$t=1/1000$**.

## The rate at every scale

Define $r_k=t$ and $r_i=(r_{i+1}+p_{i+1})/4$ for $i<k$.
The following backward induction uses the actual two solutions.
By `Bon.beta_ok` each input at $i+1$ lies in
$[54x_{i+1}/100,173x_{i+1}/100]$. Both individual charge bounds hold
there. Given the difference bound $u_{i+1}r_{i+1}$,
`Certified.stars` and `Bon.corr_successor` give the difference bound
$u_i r_i$ for $Q_i-Q'_i$. For the coupling, write the two
`Bon.paysStep` identities with their common move $m_i$ and the two
outputs $P_i,P'_i$ of `posted`. Then

$$
\begin{aligned}
\beta_i&=\beta_{i+1}+m_i-P_i,\\
\beta'_i&=\beta'_{i+1}+m_i-P'_i,\\
\delta_{i+1}-\delta_i &= P_i-P'_i,\\
|\delta_{i+1}-\delta_i| &\le 100D_i(r_{i+1}+p_{i+1}).
\end{aligned}
$$

The last line is the second conclusion of the same call to
`Certified.stars`. By `Prices.increase`, $s_i\le s_{i+1}$.
The estimate `prices_sum` in [Stage.Prices](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Stage/Prices.lean)
gives

$$
a_i=\frac{100D_i}{s_{i+1}}\ge0,\qquad
\sum_{i<k}a_i\le\frac{100}{400}=\frac14,\qquad
p_{i+1}\le \frac{s_i}{s_{i+1}}p_i+a_i(r_{i+1}+p_{i+1}).
$$

Write $R_i=4^{k-i}r_i$ and $B_i=4^{k-i}p_i$. Thus

$$
R_i=R_{i+1}+B_{i+1},\qquad
B_{i+1}\le B_i/4+a_i R_i,\qquad B_0=0.
$$

In particular $R_i+B_i\le R_0$. For $i>0$ the left hand side is
$R_{i-1}$ and the sequence $R_i$ is decreasing. Now telescope

$$
\begin{aligned}
3R_{i+1}-B_{i+1}
 &=3R_i-4B_{i+1}\\
 &\ge 3R_i-B_i-4a_iR_i\\
 &\ge 3R_i-B_i-4a_iR_0,\\
3t-B_k &\ge \left(3-4\sum_{i<k}a_i\right)R_0\ge 2R_0 .
\end{aligned}
$$

This proves the following estimates, including the top and bottom
endpoints in the first line.

$$
\begin{aligned}
r_i+\frac{|\delta_i|}{s_i}
 &\le\frac{3t}{2}\,4^{-(k-i)},\\
|\delta_{i+1}-\delta_i|
 &\le 150t\,4^{-(k-1-i)}D_i \qquad (i<k).
\end{aligned}
$$

The first coefficient is $3/1000$ for arbitrary initial arrays satisfying
the two original budgets and $3/2000$ for a sharp start. The corresponding
second coefficients are $3/10$ and $3/20$. See
[PriceQuarter](PriceQuarter.lean). The factor $3/2$ is optimal for the
displayed scalar recursion alone. Take $R_0=1$, $a_0=1/4$, all later
$a_i=0$ and equality for each $B_{i+1}$. For $i\ge1$,
$B_i=4^{-i}$ and $R_i=1-\sum_{j=1}^i4^{-j}=2/3+4^{-i}/3$.
This example makes no assertion of saturation by the lattice flow.

## The physical bare coupling

Take the same reference $x$ at all depths. For $D=P.\delta$ the
sequence $D_i$ is bounded and tends to zero by `Setting.error_zero`
in [Step10](../../../formal/overlay/Paper/Step10.lean) applied to
the setting with reference $x$. Let $1\le c<4$. Since $\delta_0=0$,
finite summation in the opposite order gives

$$
\begin{aligned}
\sum_{i=0}^k c^{k-i}|\delta_i|
 &\le \sum_{j=0}^{k-1}\sum_{i=j+1}^k c^{k-i}|\delta_{j+1}-\delta_j|\\
 &\le 150t\sum_{n=0}^{k-1}
         4^{-n}\left(\sum_{m=0}^n c^m\right)D_{k-1-n}.
\end{aligned}
$$

Here $n=k-1-j$ and $m=k-i$. The positive kernel has sum

$$
\sum_{m=0}^{\infty}c^m\sum_{n=m}^{\infty}4^{-n}
=\frac{4}{3(1-c/4)}.
$$

Bound its tail by the tail sum times $\sup_j D_j$. Every fixed finite
initial sum tends to zero as $k$ grows. This proves convergence to zero
even with the weight, uniformly in the period whenever $x,D,L$ are the
same. In particular the kernel sum for $c=1$ is $16/9$.

The coefficient of the smooth Wilson integral is $\beta'_k-d$ by
[PriceRetune](PriceRetune.lean). In the article's convention this gives

$$
\lim_{k\to\infty}\left[\beta_k-(\beta'_k-d)\right]=d,\qquad
\lim_{k\to\infty}\left[\frac1{g_{\rm sharp}^2}
                  -\frac1{g_{\rm smooth}^2}\right]=\frac d4 .
$$

The sign follows from the order of the difference. For a positive-type
cutoff satisfying the support and matching hypotheses,
[the three-point bound](../connected-cutoff/Matched.md) gives
$d\ge 2{,}000{,}000/\pi^2$. No existence assertion for that extra
cutoff condition is needed in the comparison.

## Fixed retained level before division

Fix the period and a level $j\le k$. Write $N=\mathrm{cell}(m,B,L,j)$,
$V_N=\mathrm{sites}(N)=(\mathrm{More}(N).\mathrm{val})^4$,
$p=T.a(j)$ and $\lambda=(3t/2)4^{-(k-j)}$. Use the two compensated
fields and denominators of `Budget.Correction`,

$$
F=e^{-v_j}\mathrm{denZ}_j,\quad z=e^{-v_j}\mathrm{partitionZ}_j,\qquad
F'=e^{-v'_j}\mathrm{denZ}'_j,\quad z'=e^{-v'_j}\mathrm{partitionZ}'_j .
$$

In the constants below $V$ is the original `Grace` and $W$ the
original `GivenX`. Define

$$
\begin{aligned}
J_j &= \mathrm{jumpTax}(p,\mathrm{More}(N),K.\mathrm{top.clip},
                                      K.\mathrm{top.paths}),\\
W_j &= \exp\bigl(\mathrm{taxPart}(V,p,2x_j)V_N+
    \mathrm{flagBill}(N,u_j/1000,u_j/1000,\mathrm{cashU}(W.C))\bigr).
\end{aligned}
$$

As soon as $\lambda s_j |J_j|\le 1/2$ and $\lambda u_j V_N\le 1/2$,
the two smallness tests of `Record.Cart` hold. All remaining entries
of that certificate are the common spine and month, the new cost
bound and the coupling estimate. In
[Stage.Limsup](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Stage/Limsup.lean)
the two individual ledgers are obtained by `frostQ` from the original
charges, without a difference estimate. The bound on `past` uses
$\beta'_j\le 2x_j$ and `Window.energy_low`. Applying
[Record.on_trace](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Continuum/LaurelGold.lean)
with the new two differences gives

$$
\begin{aligned}
\sup_y\|F(y)-F'(y)\|
 &\le W_j\,\mathrm{paceZ}(p,N,K.\mathrm{top.clip},K.\mathrm{top.paths},
                                   \lambda s_j,\lambda u_j)\\
 &\le W_j\lambda(2s_j|J_j|+3u_j V_N)=:\varepsilon_{k,j},\\
|z-z'| &\le \int\|F(y)-F'(y)\|\,d\mathrm{city}(y)
       \le\varepsilon_{k,j}.
\end{aligned}
$$

The last line uses `integral_beam`, the unit norm of the vacuum
vector, `Bon.warm` and the probability normalization of `city`.
All constants preceding $4^{-(k-j)}$ are fixed at this period and
level. They grow with the volume.

## Nonvanishing on the elected periods

The family chosen in [PriceFamily](PriceFamily.lean) has broad
quantifiers. The next conclusion uses the narrower choice in
[PriceCourse](PriceCourse.lean). The choice matters even for the
frequency in the fixed point equation.

Use a course $Y$ supplied by [Preparation.heat_election](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/LocalLimit/Voyage.lean).
It gives a preparation with $P.x$ above any specified threshold,
a strictly increasing list of periods $Y.\mathrm{ir}(i)$ and a common
strictly increasing sequence of depths $k=Y.\mathrm{uv}(l)$. Take a
cutoff satisfying `IsCutoff` and vanishing when the size exceeds $P.J.k$.
For each period use the `Tape` chosen by $Y$.

* `FromShot.paid` gives the sharp `Bon` and `FromShot.issued` gives
  a solution at anchor zero with the exact parcel Gram data and wave.
* The month is `Y.meter`, the cape is `(Y.voyage i).CapeT` and
  the frequency is `Preparation.gaugeFreq P (Y.tile*P.M)`. Its
  argument is the base period even at a later rung.
* Apply `price_retuned` to this sharp branch. The depth at which the
  smooth launch is available is independent of the period. A solution
  can be selected before any retained level or test. Its physical
  numerator at the top has the exact smooth Wilson interpretation.

At any fixed period and level, take $l$ beyond the period's `kick`
and large enough that $k\ge j$. By `Course.each_level` and
[Priced.lower and Priced.rate](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/EveryLevel.lean),

$$
0<\eta_j=\exp(-Y.\mathrm{charge}(j)V_N)\le |z|,\qquad
\sup_y\|F(y)/z\|\le M_j=\exp(Y.\mathrm{debt}(j)V_N).
$$

When $\varepsilon_{k,j}\le\eta_j/2$, the smooth denominator satisfies
$|z'|\ge |z|-|z-z'|\ge\eta_j/2$. Hence

$$
\begin{aligned}
z'\left(\frac Fz-\frac{F'}{z'}\right)
  &=F-F'-(z-z')\frac Fz,\\
\sup_y\left\|\frac{F(y)}z-\frac{F'(y)}{z'}\right\|
  &\le \frac{2(1+M_j)}{\eta_j}\varepsilon_{k,j}.
\end{aligned}
$$

The Lean draft also gives a route to this qualitative comparison
independent of the sharper rate. Apply `Branch.limsup` with tolerance
$\min(\varepsilon,\eta_j/2)$ before division. The two offsets cancel
in the respective normalized vectors. This use of the election does
not give the bound at every prescribed pivot or every period.

## What converges

For an integrable retained operator mark $H_k$ use the operator norm
on the Fock space and the $L^1$ norm for `city`. The two normalized
readings of [OrbitDual](../connected-cutoff/OrbitDual.lean) satisfy

$$
\left|\mathrm{retainedRatio}_{\rm sharp}(H_k)
      -\mathrm{retainedRatio}_{\rm smooth}(H_k)\right|
 \le \frac{2(1+M_j)}{\eta_j}\varepsilon_{k,j}\,\|H_k\|_1.
$$

Indeed the difference is a single integral of the vacuum contraction
of $H_k$ applied to the difference of normalized vectors. The pointwise
bound follows by the operator norm, then integration gives the formula.
It tends to zero whenever $4^{-(k-j)}\|H_k\|_1\to0$.

The sharp functionals have norm at most $M_j$ on the tail. At each
period and retained level the space of integrable marks is separable.
Extract a diagonal subsequence on countable dense sets at the countably
many pairs of period and level. For a fixed mark the difference
between its values at two late indices is bounded by the corresponding
difference for a dense approximant plus $2M_j$ times its approximation
error. This yields convergence for every fixed integrable mark. The
smooth values have the same limit on this subsequence.

A fine local field transported through the two flows still needs a
common approximation at a retained level. In particular the two
successive block kernels may have different input couplings and waves.
[MeshLocal](../connected-cutoff/MeshLocal.lean) specifies an absolute
residual on the sharp side. The two residuals for renormalized local
insertions have not been bounded here. No spectral gap is assumed.
