# Recovering the sign from a finite reflection test

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
· U1.U05, U1.U11, U1.U18 · original adjoint overlap

**Conditional implication.** `SectorGap.conditional_of_currents` gives
the same `Outcome` as `conditional`. It replaces the two energy tests
in [the family](SectorGap/GridEnergy.lean) by estimates of a connected
plateau and a pair of reflected finite sums. It retains the disk bound,
one-point estimate, small-box lower bounds, bare coupling, shift, twist,
and the full programme on every selected sequence. The calibration,
reflection and estimates on the interacting law are open. The proof
does not construct them by naming the charges in the selected sector.

## Conventions and source

The starting point is
[Vacuum energy sign, Lemma 3 and equations (14)–(20)](../overlap_adjoint_20261205/overlap_vacuum_energy_sign_dec25.md),
with [the energy and its limits](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md)
and [the fixed-period flux](../overlap_adjoint_20261205/overlap_flux_fixed_period_dec30.md).
The finite linear-combination strategy has a November precedent in
[Garret.coreSchwarz, lines 24–31](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/Reconstruction/AllGrades/GChess.lean#L24-L31).
That comparison motivates the use of a signed vector. No SU(5) lemma
or spin convention is imported as a statement about this measure.

Write $V=L_i^4$ and use time coordinate 0 in Lean, 4 in the note. The
fixed-cutoff energy is the original
$e_N=-3(\log(Z_P/Z_A))'/(4\pi^2 V)$, differentiated in the bare
coupling. The positive coefficient $a$ in this discussion is the Ward
coefficient, independent of cutoff along the extraction. It differs
from the trajectory's lattice spacing.

[Box.entry](SectorGap/FluxWords.lean) reads the connected function
`D.R.corr` with first letter $\bar U_{\nu\alpha}$ tested on
$\partial_\nu h$ and second letter $U_{0\alpha}$ tested on $g$. The
plateau $h$ is one around the compact support of $g$, with $\int g=1$.
Define
$$
 E_{\alpha\nu,N}=\operatorname{corr}_N(\bar U_{\nu\alpha}(\partial_\nu h),
 U_{0\alpha}(g)),\qquad
 q_N=-\tfrac12\operatorname{Re}\sum_{\alpha,\nu}E_{\alpha\nu,N}.
$$
[Matches](SectorGap/FluxEnergy.lean) asks that
$\sum_\nu E_{\alpha\nu,N}+a e_N\to0$ **for each spin**. If the
charge identity has diagonal coefficient $-ae\,t^0_{\alpha\alpha}$
and $e_N\to e$, this follows from $t^0_{\alpha\alpha}=1$.
Then $q_N\to ae$. In the notation of the paper the inward plateau
reads $2m$, the outward flux is $\Phi=-2m$ and $q=\Phi/2=-m$.
Time reflection contributes a minus sign, removed from the two-point
integral by simultaneous inversion and exchange of the two spatial
points. These signs must be checked with the actual labels at use.

At a fixed period a panel specifies three positive-time tests and,
for each spin, one finite common list of allowed one-letter words.
The coefficients $z_{\alpha j u}$ expand $U_{0\alpha}$, with the
corresponding test on every nonzero summand. The support margin $d>0$
holds in every coordinate and $x_0\ge d$ throughout each support.
Let $B_{\alpha,uv}$ be `Ordered.wordO` on the reflected first word
followed by the second. Its prescription is `X.D.z`. Set
$$
 M_{jk}=\sum_\alpha\operatorname{Re}
       \sum_{u,v}\overline{z_{\alpha j u}}B_{\alpha,uv}z_{\alpha k v}.
$$
For $w=(3,-3,1)$ it suffices to know that the real part of the
quadratic form of each $B_\alpha$ on $\sum_j w_j z_{\alpha j}$ is
eventually above $-\eta$ for every $\eta>0$. This follows from
`ReflectionPositiveO` on periods eligible for that very prescription.
Neither finite-cutoff positivity nor uniformity over moving panels is
needed. Supplying reflection after a later coupling selection would
not establish this preselection hypothesis.

## Why these three dilations

For nodes $x_j=1,2,3$, $\sum w_j=1$ and
$\sum w_jx_j=\sum w_jx_j^2=0$. Thus $w^\top M w$ reads the constant
term of any bivariate quadratic at $(0,0)$. The signed test need not
resolve any of its five other coefficients. An entrywise discrepancy
$b$ costs at most $49b$. This constant is attained by the positive
rank-one error $b(1,-1,1)(1,-1,1)^\top$. For any row formula exact
on quadratics with nodes in $[1,3]$, the polynomial $2(x-2)^2-1$
has absolute value at most one there and value seven at zero. The
row's absolute sum is therefore at least seven, even with more nodes.
This proves sharpness for tensor products of these row rules, with
the stated interval and error norm.

A check of the principal pairs alone fails. On these nodes
$M_{jk}=-1-x_j^2+10x_jx_k-x_k^2$ has positive diagonals and all
two-by-two principal minors nonnegative. Yet $w^\top M w=-1$.
See [the exact algebra](SectorGap/FluxFilter.lean).

## The cylinder estimate

Here is how the balance in the paper leads to the hypotheses of
[Flow](SectorGap/FluxFlow.lean). Take $n\ge2$, $R=n^5$,
$\tau=n^{-4}$. With $\phi$ smooth, real and compactly supported,
$\|\phi\|_2=1$, set $\phi_R(y)=R^{-3/2}\phi(y/R)$ and
$\chi_R=\phi_R*\phi_R(-\cdot)$. If $g_\mu$ is the contracted current
two-point function of Lemma 3, use
$A(s)=\int \chi_R(\mathbf z)g_4(s,\mathbf z)\,d\mathbf z$.
Set $F(0)=0$ and $F'=h^{\rm far}$ from (16)–(19). For a scale
constant $B=aC$, the required scalar estimates are

* $|A(1)-F(1)-f|\le B/n$ for the candidate half-flux $f$,
* $A'=h^{\rm far}+h^{\rm near}$ and
  $|h^{\rm near}(s)|\le 2 B n^{-9}s^{-3}$ on $[\tau,1]$,
* $|(h^{\rm far})''|\le B n^{10}$ on $[0,1]$ with the indicated
  derivatives for $F$.

For example the near estimate with loss $1/4$ in the note gives
$R^{-2}s^{-3-1/4}\le n^{-9}s^{-3}$ for $s\ge\tau$.
The far estimate costs $R^2$. The unit-cylinder term in (16) costs
$O(R^{-2})$ with the original normalized flux. This paragraph
identifies sufficient analytic estimates. No assertion about
uniform validity of (16) on the actual sequence is made.

Use the explicit barriers $B n^{-9}s^{-2}\pm(A-F)(s)$.
Between $s$ and 1 the change of $A-F$ costs at most $B/n$.
Three applications of the mean value inequality at zero give
$$
 |F(s)-F'(0)s-F''(0)s^2/2|\le B n^{10}s^3.
$$
For $s\le12\tau$ this costs at most $1728B/n^2$. In particular the
pointwise error for $A$ from the quadratic with constant $f$ is at
most $1730B/n$. Both estimates are in
[FluxTaylor](SectorGap/FluxTaylor.lean) and
[FluxFlow](SectorGap/FluxFlow.lean). They require no monotonicity
of $A$ or vanishing of $F''(0)$.

One implementation of the time tests is
$(x_j\tau)^{-1}\rho(t/(x_j\tau))\phi_R(\mathbf y)$, with $\rho$
a probability bump supported in $(1,2)$. The lags are
$s=\tau(x_j t+x_k u)$ with $(t,u)\in[1,2]^2$.
[The averaging lemma](SectorGap/FluxAverage.lean) even permits any
single positive normalized linear functional on continuous profiles
on this square. It must be shared by the nine entries. Integrating a
quadratic in $s$ gives a bivariate quadratic in the nodes with the
same constant. Together with errors $B/n$ in fitting $M$ and $B/n$
in fitting $q_N$ to $f$, the resulting discrepancy is at most
$1732B/n$. The fit is an explicit physical hypothesis. Neither
positive support nor linearity by itself identifies the ordered
lattice word with a continuum profile.

## Order of the choices

Fix $K$. `Floors` means that along the chosen cutoff sequence,
eventually $e^{-W}Z_A\ge e^{-VK}$ and $Z_P/Z_A\ge q_*>0$.
The floor $q_*$ can vary with the sequence. A positive ratio limit
and limiting deficit $H<K$ give both floors.

1. `Small` asks, for every $\eta>0$, for one $C>0$ before $K$,
   period, coupling or sequence. On a further cutoff subsequence it
   asks for calibration and simultaneous entry bounds
   $|E_{\alpha\nu,N}|\le a C e^{\eta K}$ infinitely often.
   Summing the eight entries with the half-trace, taking $K=H+1$
   and passing along those cutoffs gives $|e|\le4Ce^\eta e^{\eta H}$.
2. `Cylinders` lets $C$ depend on the **whole** proposed sequence
   of increasing periods with their couplings, cutoff sequences and
   floors. For each $n\ge2$ one period from that sequence suffices.
   At that period the panel, $a>0$, calibration, $f$, flow and mean
   are fixed before the two fitting bounds have to hold together
   infinitely often. If an eventual balance of precision $\epsilon$
   failed, choose a sequence of failures and take
   $n=\max(2,1732 C/\epsilon)$. Its one successful cylinder gives
   a contradiction. This argument makes no uniform diagonal
   interchange of cutoff and period.
3. Taking $K+1$ for the floors and precision $\epsilon/49$ gives
   $-e\le\epsilon$ eventually in the period at $H\le K$.
   [Inputs.grid](SectorGap/FluxEnergy.lean) now returns the exact
   original family input. The new application is in
   [Application.lean](SectorGap/Application.lean).

[check_flux.py](check_flux.py) exercises the filter, the missing
three-way obstruction, spin trace and rational scale estimates.
[Reproduction and proof status](replay.md).

Li Botao, operator. OpenAI Codex GPT-6, AI author.
31 December 2026 UTC. Independent scientific review pending.
