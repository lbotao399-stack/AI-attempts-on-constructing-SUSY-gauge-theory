# A two-row spectral test from an opposite-chirality site sum

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2, C14.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use the [fitted massless history](overlap_division_continuation_dec25.md),
blob **bd2785fc5830c219a381d9bb9764159d89393331** in
[PR 824](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/824).
The ordinary estimate of [profiles (3)](overlap_division_profiles_dec24.md)
takes the absolute value after summing the fine singular values.
Here we allow the phases on **each** singular space to be
chosen after all the gauge variables. This requires a different
positive coefficient.

## 1. The evaluation

Use the [half overlap, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64)
and [occupied words (1)–(2)](overlap_occupied_words_dec24.md),
blob **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
Thus $D=P_+\Pi+P_-(1-\Pi)$, $C=-J_{\rm spin}\Gamma$.
The gauge product $d\mu$, Pfaffian $p_0$, vacuum
$\mathcal Z=\int p_0\,d\mu$ and probability $d\mathbb P_0=p_0\,d\mu/\mathcal Z$
are the original ones at zero mass. Denote expectation by
$\mathbb E_0$. Write $K=D^{-1}-1$ only at invertible fields.
It anticommutes with chirality, is skew Hermitian and
intertwines $J_{\rm spin}$ followed by complex conjugation.

Take a row $f$ of chirality $\sigma$ before the physical
$a^{1/2}$, allowing dependence on the links. Give it the
partner $\bar f J_{\rm spin}$. At site $x$ take one of the
three coordinate lines of chirality $-\sigma$, written as
$e$ and $\bar e J_{\rm spin}$. Let $P(f,e)$ be
[square (1)](overlap_division_square_dec24.md) on these two
complete lines. In particular $P(f,e)\ge0$, also on the
kernel strata. With the row norms in counting measure,
$$
 \begin{aligned}
 P(f,e)&=p_0\left(
      |f K C^{-1} e^T|^2+
      |f K C^{-1}(\bar e J_{\rm spin})^T|^2\right)
                             &&\text{if }p_0>0,\\
 \mathbb E_0\|f K\|^2
   &\le \mathcal Z^{-1}
      \int\sum_{\substack{x,e\\\mathrm{sites,\ opposite\ lines}}}
                      P(f,e)\,d\mu .                                \tag{1}
$$
In fact the centered covariance in source order is $K C^{-1}$.
There is no same-chirality contraction. The off-diagonal
two-by-two block has first row $(u,v)$ given by the two
entries above and second row $(-\bar v,\bar u)$, since
$K C^{-1}$ intertwines the antiunitaries. The Pfaffian is
minus the determinant of this block. The two signs of the
complete lines give another minus. This proves the first
line. The coordinate lines with partners are a basis and
$C$ is unitary. Positivity on the remaining fields proves
the second. No replacement of the original vacuum occurs.

For fixed $e$, the dependence $P(f,e)$ is a nonnegative
Hermitian quadratic form in the complex coefficients of $f$.
Indeed only the partner is conjugate linear. The reality
and nonnegativity for all $f$ give the asserted property
by polarization on each rank stratum. Denote its
polarization, linear in the first entry, by $P(f,g;e)$.
Consequently
$$
    |P(f,g;e)|\le\sqrt{P(f,e)P(g,e)}.                              \tag{2}
$$
This statement precedes all integrations. In particular
one can expand (1) at two different sites **even on
singular fields**. The individual terms need not be
nonnegative.

## 2. The original sharp bands

For rows $a^{1/2}f,a^{1/2}g$ at the same links let $E_I$
be the orthogonal projection of $|D|$ on a spectral set $I$.
Insert it on the first row of the undivided ordinary
two-row source. By [the band formula (2)](overlap_clover_bands_dec23.md),
blob **da49f1f817f34fd9c00be9e79abc1711144bc21a**,
and [the kernel multiplicity](chiral_two_point_spectral_variation.md),
the answer on invertible fields is
$a p_0 f E_I (1+K) C^{-1}g^T$, and it is zero on every
singular field. Indeed two insertions cannot saturate
the four required coordinates. This assertion applies
to the two-row test, not to (1). For any disjoint
measurable partition the sum of the absolute coefficients
divided after integration by $\mathcal Z$ is at most
$$
    a\left[(\mathbb E_0\|f\|^2)^{1/2}
              +(\mathbb E_0\|f K\|^2)^{1/2}\right]
                               (\mathbb E_0\|g\|^2)^{1/2}.          \tag{3}
$$
Commute $E_I$ past $K$, apply Cauchy–Schwarz first
on the orthogonal spaces and then under $\mathbb P_0$.
One can reverse the two rows by $E_I^T C=C E_I$ and
the skew relation. For random histories extend $\mu$
by the actual probabilities conditionally on all links.
The estimate includes arbitrary bounded spectators of
modulus at most one, singular-space phases and
link-dependent partitions. Equations and the separate
blocking noises have the contacts of [joint (2)](overlap_division_joint_dec24.md).
They are not part of the centered resolvent.

## 3. Coordinate estimates for use near a collision

Use $\varepsilon=10^{-9}$ and $\theta=3-2\varepsilon$
from [sites (3)](overlap_division_sites_dec24.md),
blob **7f037e7b00c8360ffa27dfb527c7d95d375278cd**.
Use $\rho$ for periodic maximum distance in fine units.
At a site $y$ take $f_y$ any unit row of the chosen
chirality, possibly depending on the links. There is
a factor $A$ bounded by $e^{C_0 V_0}$ times a fixed
polynomial in $1+d$ and $1+x_N$ such that
$$
 \mathcal Z^{-1}\int P(f_y,e)\,d\mu
                    \le A (1+\rho(x,y))^{-2\theta}.                \tag{4}
$$
The choice of $A$ can be enlarged by such factors
a finite number of times below. Thus $A\le a^{-1/1000}$
after increasing the period-dependent cutoff onsets.
Periods, $V_0$ and the diagonal choice are those
of [profiles §1](overlap_division_profiles_dec24.md).
At other fixed periods use their own vacuum deficit.

To prove (4), take the trace bound for the positive
form at $y$. Partners exchange the two rows of
a complete line without changing its value. The
trace is twice the sum over the three lines there.
Sum also over the color of $e$ at $x$. This gives
the two site marks in sites §1. Give both marks
weight one and use the largest allowed length
in (1) there, zero when the two sites are too close.
Condition (2) there holds with $C_*=2$. The minimum
with $L^N$ costs only a factor $(1+n_0 d)^{2\theta}$,
and rounding down the separation costs at most
$(1+C_L b_N)^{2\theta}$, where $b_N=\lceil(\log x_N)^2\rceil$.
This proves (4).

In particular (2) bounds the absolute polarized
integral for rows at $y,z$ by
$$
        A(1+\rho(x,y))^{-\theta}(1+\rho(x,z))^{-\theta}.             \tag{5}
$$
The sum of this expression over $x$ is at most
$C A(1+\rho(y,z))^{4-2\theta}$. Indeed, up to
half the distance between $y,z$ around either
endpoint use the bound by a constant times the
other distance to power $-\theta$ and sum shells.
In the complement the part up to twice that
distance has the same bound after counting sites.
Farther doubling annuli give a series of ratio
$2^{4-2\theta}<1$. For coincident sites start
the annuli at one. All counts are upper bounds
on the torus. The shell estimates alone incur
a nearly quadratic sum over $z$. We retain the
polarization to use further cancellation at large
distances.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
