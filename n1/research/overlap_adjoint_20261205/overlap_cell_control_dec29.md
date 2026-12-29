# Independent estimates on the transported-cell test

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input 2228a9d9](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2228a9d94a09f9d42a2e9b49110934b2532b5116).

The [first review](SharpResonance/review_8187530667.md),
[second calculation](SharpResonance/review_8187634951.md) and
[follow-up](SharpResonance/review_followup_8187653127.md)
concern the interpolation of a fixed source. Here the test itself
changes. We give estimates on the new test without using the
unweighted comparison error of [Sharp (1)](overlap_cell_sharp_dec29.md).
In particular none of the estimates uses interpolation in a mass.

Use [Cell means (1)–(6)](overlap_cell_inverse_dec29.md) and
[Moments (1)–(8)](overlap_cell_moments_dec29.md), with
[Independent cuts (7)–(8)](overlap_window_spectator_dec29.md)
and their respective hypotheses, including
[November §§7–16, 48, 118–120 and 122.2](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
Keep the fixed period $d$, fixed retained level $s$, candidates
on the terminal plateau and the original bracket, including the
whole history before the Pfaffian. With $a=a_N$ write
$P=P_s(\varnothing)=\|\mathcal W_s(\varnothing)\|$.
Each $w_i$ is one of the rows of Moments §1. Use the **single
uncut row** $T_M(w_i)$ in all the statements below. In particular
the assignment in Sharp (3) on higher intervals is unnecessary.

## 1. Sharp inputs without a cofactor

Write $E_C$ for the sum of the actual whole height projections
in a cell $C$. For every $p\ge1$ and every disjoint partition,
$$
 \left[P_s(\rho)
 \left(\frac1a\sum_{\substack{C\\\mathrm{cells}}}
                  \|T_M(w)E_C\|^2\right)^{p/2}\right]
     \le C_p(1+N)^{-p\delta/2}+\varepsilon_N .                       \tag{1}
$$
Here $\delta$ and the rapid remainder $\varepsilon_N$ are those
of Moments. The additional complete lines in $P_s(\rho)$ use
$\rho=a^2\exp(-\sqrt{x_N})$ of [Positive (1)](SharpResonance/positive.md),
where $x_N$ is the running parameter of
[Interval (1)](overlap_window_interval_dec28.md).
All claims with $P_s(\rho)$ also hold with $P$ or $p_0$.
For a measured row only the rapid term is needed.

Indeed orthogonality bounds the sum by $\|T_M(w)\|^2$. Use
Moments (2) on $P$. For $P_s(\rho)-P\ge0$ use its rapid bracket
from Positive and the pointwise polynomial bound for
$\|T_M(w)\|/\sqrt a$. The estimates apply on the kernel as well.
The matrix acting on the right of $w$ kills the entire space
of transported cell differences. Even on a single full cell,
evaluation on the resulting row space cannot distinguish any
two spinors with the same transported sum there. The bound
(1) requires both the overlap floor and the measured estimates
on the actual law.

For completeness, putting $R=\rho/2$ in
[Comparison (3)](SharpResonance/comparison.md) with these rows
gives an absolute estimate on their whole sharp coefficient
$\mathcal W_s(z;\mathbf c)$ at mass variable $z$ in that formula.
With $m$ the number of rows, $\mathbf c$ an ordered tuple
of heights and $[z^j]$ coefficient extraction,
$$
 \left[\sum_{\substack{j\ge0\\\mathrm{mass\ powers}}}
    R^j\sum_{\substack{\mathbf c\\\mathrm{height\ tuples}}}
        \|[z^j]\mathcal W_s(z;\mathbf c)\|\right]
 \le C_m (a/\rho)^{m/2}(1+N)^{-m\delta/2}.                            \tag{2}
$$
Use (1) with $p=m$ on the full spectrum and Hölder under the
single weight $P_s(\rho)$. This bound grows with the cutoff.

There is a direct application at every positive mass $0<z\le R$.
In a difference of the original and cell readings, change any
subset of the ordinary rows at heights in $[0,1/(8M)]$. Leave
the remaining rows unchanged. The left side of (2), applied
to this difference and summed over the indicated tuples, is
bounded by
$$
                    C_m 4^{-r} P_N (a/\rho)^{m/2},
                    \qquad r=(1+N)^2 .
$$
In each telescoping term first restrict the difference row
to the **entire** interval. Cell means (6) bounds its norm by
$101\,4^{-r}\sqrt a P_N$. Now apply Comparison (3) to this one
fixed row and the other rows of norm at most $101\sqrt a P_N$,
then restrict the sum. Use $[P_s(\rho)]\le C$. The result is
smaller than every fixed power of $a$ on the plateau. In
particular for strictly positive masses one can compare the
two sets of rows directly using the invertible matrix of
Comparison (1). The $j=0$ term already proves the massless
comparison as well. This proof avoids the height count and
the spatial hierarchy in Sharp §2. We next give estimates
with uniform constants on the test itself.

## 2. An unweighted pair

In this section read the empty output component on two opposite
rows $w,v$. For $c>0$ use $A_c$ of
[Edges (1)](overlap_window_edges_dec28.md).
With $q_N$ the mass unit of [Energy (2)](overlap_energy_units_dec29.md),
for $0<\lambda\le1\le\Lambda$ and $0<\eta<1$,
$$
 \begin{aligned}
 \left[p_0\sum_{\substack{0<c\le\lambda q_N\\\mathrm{heights}}}
    |A_c(T_M(w),T_M(v))|\right]&\le C\lambda,\\
 \left[p_0\sum_{\substack{c\ge\Lambda q_N\\\mathrm{positive\ heights}}}
    |A_c(T_M(w),T_M(v))|\right]&\le C_\eta\Lambda^{-1+\eta}.
 \end{aligned}                                                       \tag{3}
$$
In particular the unrestricted absolute sum is bounded. The two
independent cuts coincide on a nonzero term. A kernel term is
impossible for just this pair since the two chiralities separately
have even kernel dimension. Here $q_N$ is used for estimates
inside the window. The physical partition still uses $c/a$.

To check the lower tail directly, Energy (4) gives
$q_N[p_0\|w K\|^2]\le C$ for the retained rows. For a measured
row use [Measured (1)](overlap_window_measured_dec28.md) on
the nonnegative term with no output coordinates, as in Energy
(4). In fact its bound is rapid, since $q_N/a$ is bounded by
[Mass unit (8)](overlap_window_mass_unit_dec29.md).
By Moments (2), $q_N[p_0\|T_M(w)K\|^2]\le C$. Energy Lemma 1
at $\lambda q_N\le1/2$ and Cauchy–Schwarz give the first line
of (3). Initial cutoffs can be omitted on the candidate interval.

For the upper tail first take $\Lambda\le(1+a/q_N)^{2/\eta}$. For
retained rows apply [Tight (1)](overlap_window_tight_dec29.md)
with exponent $m=1$ and $p_0\le P$. Replacing the endpoints
by $T_M$ costs the rapid pointwise bound of Moments (7)
against $p_0$. For a measured endpoint the original sum is
rapid by the preceding measured estimate and
$\sum_{\substack{c>0\\\mathrm{heights}}}|A_c(w,v)|
\le\|w K\|\|v\|$.
All these rapid bounds absorb $(1+a/q_N)^{2/\eta}$, polynomial
on this interval for fixed $\eta$ by Mass unit (8). Above this
threshold apply (1) with $p=2$ on both ends and use orthogonality.
The result is at most $C a/(\Lambda q_N)$, where
$a/q_N\le\Lambda^{\eta/2}$.
This proves (3) without a comparison of whole sharp words.

## 3. The full output with independent heights

At fixed $m\ge2$ leave any one position $j$ unrestricted. Then
$$
 \begin{aligned}
 &\left[\sum_{\substack{c_1,\ldots,c_m\ge0\\\mathrm{height\ tuples}}}
      \left(\prod_{i\ne j}\min(1,c_i/a)\right)
    \left\|\mathcal W_s\big(T_M(w_1)E_{c_1},\ldots,
                                    T_M(w_m)E_{c_m}\big)\right\|\right]\\
 &\hspace{30mm}\le C_m(1+N)^{-\delta\lceil(m-1)/2\rceil}.
 \end{aligned}                                                       \tag{4}
$$
The $m$ spectra are summed independently. Keep every subset
of the **original** output $B$ in this norm. Heights may agree.
Joint masks of modulus at most one may be chosen on the draw.

First consider the singleton
$$
 J=P^{-1}\sum_{\substack{c\ge0\\\mathrm{heights}}}
                        \|\mathcal W_s(T_M(w) E_c)\|
 \quad(P>0),\qquad J=0\quad(P=0).
$$
By [Signed (2)–(3)](../mass_gap_u08_spectral_20261228/critical_signed_dec28.md)
all these kets vanish at $P=0$. Using the pointwise row cap,
the same inequalities give
$$
 [P J^2]\le 2\left[\|T_M(w)\|^2
                  \sum_{\substack{e\\\mathrm{fine\ lines}}}P_s(e)\right]
              \le P_N,\qquad [P J]\le C .                          \tag{5}
$$
For the first bound use [Probe (1)](overlap_window_probe_dec28.md).
For the second, the original row has bounded singleton integral
by Independent cuts (8) for $B$, and by Signed (4) for a measured
row. To change this **one** input, apply Edges (2) separately to
each component of the singleton difference. There is no kernel
difference. Every positive term must pair with an output row,
leaving a coefficient bounded by $P$. The sum of the differences
on that pairing is rapid on each draw by Moments (7). There are
only finitely many output coordinates. This proves (5).

Now remove weighted positions by Edges (2). Any contributing
weighted height is positive and the partner has that same
height, or is an uncut output coordinate. Summing the absolute
pairing with its weight costs at most
$$
       \frac{\|T_M(w_i)\|}{\sqrt a}
         \frac{\|T_M(w_k)\|}{\sqrt a}
$$
for two displayed rows, including an unweighted partner.
For a partner from $B$ one may first use its own $T_M$ on
that pairing at rapid pointwise cost by Moments (7). The
remaining output stays original. Each such bound is
$C(1+N)^{-\delta}$ plus a nonnegative pointwise polynomial
error whose $P$-weighted integral is rapid by the pointwise
decomposition in Moments §1. A second weight on the pair
is at most one.

There are at least $\lceil(m-1)/2\rceil$ removals. After the
last removal the sum costs at most a fixed multiple of $P$
or $PJ$ by exterior coefficient restriction. Integrate the
product of the deterministic bounds by (5). In a term using
any error the whole product remains polynomially bounded
and has rapid $P$-weighted second moment. Cauchy–Schwarz with
(5) pays even the factor $J$. This proves (4), including a
possible compulsory position at $j$.

In particular on $c_i\ge a(1+N)^{-\alpha}$ for every $i\ne j$,
$\alpha\ge0$, the **unweighted** estimate has the extra factor
$(1+N)^{(m-1)\alpha}$. It tends to zero for
$(m-1)\alpha<\delta\lceil(m-1)/2\rceil$. The position $j$
can be any other height, even zero, and the choice of $j$
can be made separately on each tuple by summing the $m$ bounds.

## 4. Distinct conclusions and reproduction

Equations (1), (3) and (4) estimate the cell test itself. Equation
(4) retains weights if two or more positions are arbitrarily small.
For a general list (2) gives a growing absolute bound. Neither
claim gives a cutoff-uniform bound for the entire unweighted low
coefficient on a general list. [Physical tests (1)](overlap_cell_physical_dec29.md)
gives the unweighted *error* on that entire list, using the small
operator defect of the same map, including where the weights vanish.
This does not prove the estimate for the particular sampled
comparison in Interval, or reverse any earlier review.

From this directory, run

```sh
python3 -I -B -W error check_overlap_cell_dec29.py
(cd ../mass_gap_formal_20261227 && lake env lean -j1 --trust=0 ../overlap_adjoint_20261205/OverlapCell.lean)
```

The Python program checks the input blobs and finite rational
identities, including singular words and an oblique two-height
example. The ten Lean reports cover the numerical implications,
compressed inverse, ordered row algebra, norm bounds and finite
tuple variation. They take the geometric, analytic and physical
inputs as hypotheses. These are author checks.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
