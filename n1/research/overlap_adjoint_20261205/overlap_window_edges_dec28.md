# Positive singular heights beside an undivided exterior coefficient

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **32706cb18aa7ce442452902a3837b5411ed6860d**.

Use the massless adjoint SU(2) half-overlap of
[Four signs §§1–3](overlap_spin_limits_dec25.md),
blob **c6e4c1918bb588a343d9d1e9d32e0a35983d266a**.
Take the actual smooth gauge collar and Wilson weight,
periodic gauge links, all four antiperiodic fermion seams,
one Majorana field, the fixed positive-exponent orientation,
angle zero, trivial imposed center and the selected common
trajectory of [Common (1)–(3)](overlap_schedule_common_dec26.md),
blob **c07cdcd69795530093b3566ba10ce8640ca61923**,
on the increasing schedule, at each fixed selected period
$d=3^i$ after its onset. All heights are on the same
original matrix, before auxiliary transfer.
All estimates below are conditional
on the indicated analytic inputs, including the assumptions
of [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Interval (1)–(2)](overlap_window_interval_dec28.md)
  **813d57fed03586e065210e45446d9dc5c73369c2**.
* [Probe (1)–(4)](overlap_window_probe_dec28.md)
  **90621c1d3cae139592526bc8cb0ccfd48105dca5**.
* [Measured (1)](overlap_window_measured_dec28.md)
  **c0cbf87df7ad44c92be9fb75138ccce1c4e0abba**.
* [Words (1)–(3) and §2](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Saturation (1)](overlap_mixed_saturation_dec25.md)
  **1972710290d70692250ab243de52412510168aec**.
* [Bands (1)–(2)](overlap_clover_bands_dec23.md)
  **da49f1f817f34fd9c00be9e79abc1711144bc21a**.
* [Ordinary (1)](overlap_joint_schedule_ordinary_dec26.md)
  **661f48fbbcb25b807c71b6268f17e5e6370aefa1**.
* [Variation (1)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Comparison (3)–(4)](overlap_window_rows_dec28.md)
  **b11e4cf115877af6003019e9922ba34fba8ebaf1**.

## 1. Positive heights on each stratum

Work on one interval as in Interval §1, with
$a=a_N$, original rows $B=B_{s,N}$, comparison
$T$, difference $F=B-T$. Use the brackets, $P_N$
and $\varepsilon_N$ of Probe. For a list $R$ of
microscopic rows let $W(R)$ be the coefficient
of the centered occupied state on this ordered
list. Thus it is the empty-output component of
$\mathcal W_s(R)$, in source order. The rows may
depend on the history.

At a fixed draw take $E_c$ to be the projection
of $|D|$ on the **entire** space at the distinct
height $c$. Put $K=D^{-1}-1$ on the positive
subspace and zero on $\ker D$. For $c>0$ let
$$
        A_c(f,h)= f E_c K C^{-1} h^T,\qquad
        G_c(f,h)= f E_c C^{-1}h^T .                               \tag{1}
$$
Define $G_0$ by the same rule. These are skew
forms. In the paired coordinates of Words §2,
$E_c$ selects whole blocks, $K C^{-1}$ has the
mixed block $\sqrt{1-c^2}\,J/c$ there and
vanishes on the matching and mismatched lines.
In particular $E_c$ commutes with $K$ and
$E_c^T C=C E_c$. These facts also follow from
normality and the charge symmetry in Bands.
For $c>0$ we have $\|E_c K\|\le1/c$.

The centered characteristic polynomial on any
list is the product of the compulsory form in
Saturation (1), the empty coefficient on the
complement of the kernel, and the exponential
of the skew form $\sum_{c>0} A_c$ on the list.
Indeed on a mixed block the multiplier $c^2$
gives the two-slot entries $c\sqrt{1-c^2}\,J$
and the four-slot entry $-(1-c^2)$. No inverse
of a zero height is present. The mandatory
kernel arguments are the actual restricted rows
in their order. All rank and multiplicity strata
are measurable by finite spectral calculus. In
particular the following expansion holds on each
of them, with $R=(l_1,\ldots,l_m)$:
$$
 \begin{split}
 W(R,f,hE_c)={}&W(R) A_c(f,h)\\
 &+\sum_{i=1}^m(-1)^{i+1}
       A_c(l_i,h)\,W(R_{\widehat i},f),\qquad c>0 .                 \tag{2}
 \end{split}
$$
The last argument has no kernel component.
It must be paired by the exponential. Moving it
next to its partner gives $(-1)^{m+1-i}$ for
partner $i$, and sign plus for partner $f$.
For even $m$ this gives (2). For odd $m$ all the
remaining coefficients vanish by parity. The
same $c$ may already occur in the remaining word.
There is no condition of independent spectral
spaces for successive expansions.

## 2. Removing one endpoint

Fix $b>0,H<\infty$ and allow weights satisfying
$$
           |w_c|\le H\min(1,c/(ab))\qquad(c>0).                    \tag{3}
$$
In particular these can select any part of the
high interval $[ab,1]$, including its endpoint,
or apply a smooth cutoff with the indicated
bound at zero. They may depend measurably on
the history. Directly by orthogonality at the
two ends,
$$
 \begin{aligned}
  \sum_{c>0}|w_c A_c(f,h)|&\le
                         \frac H{ab}\|f\|\,\|h\|,\\
  \sum_{c\ge0}|G_c(f,h)|&\le\|f\|\,\|h\|,\\
  \sum_{c>0}|W(R,f,hE_c)|&\le
             \|h\|\,\Big(\sum_i|W(R,f,i)|^2\Big)^{1/2}.
 \end{aligned}                                                     \tag{4}
$$
In the last line $i$ runs over all original
coordinates. Indeed the vectors $(W(R,f,i))_i$
are projected by the mutually orthogonal $E_c$
against $hE_c$. Cauchy–Schwarz in $c$ proves the
bound, with no count of spectral spaces.

Suppose the $l_i$ are original output rows of
$B$ or bounded linear combinations of them at
fixed $s$. Let $h$ be any row with the pointwise
bound $\|h\|\le\sqrt a\,P_N$. For $f$ a row of
$F$ or an elementary measured ordinary row
$\sqrt a\,v^T$ of Measured we get
$$
 \boxed{\displaystyle
 \left[\,|W(R)|\sum_{c>0}|w_c A_c(f,h)|\,\right]
                                     \le\varepsilon_N .}           \tag{5}
$$
To see this solve (2) for the first term on
its right. For the term on its left use the
last line of (4). Moving $f,i$ to the front
in $W(R,f,i)$ leaves a component of
$\mathcal W_s(f,i)$ up to sign. The pullback
cost on $R$ is bounded by a fixed product
of coefficient norms by the exterior Gram
inequality. This gives $C H P_N S_s(f)$.
For each remaining summand of (2) the first
line of (4) costs a polynomial by Interval
(2), and $[|W(R_{\widehat i},f)|]\le C S_s(f)$
by the same pullback. Probe (4) and Measured
(1) prove (5), splitting a measured row at
its two chiralities. The bound is unchanged
for any bounded combinations at fixed $s$ taken
**after** those inequalities. In particular
skewness allows removal at either end.

## 3. Several marked pairs

Use a fixed number $r\ge1$ of pairs of slots
among the original output and measured ordinary
rows. Use distinct labels, allowing repeated
physical rows. Put $f_j,h_j$ on pair $j$ and
keep the remaining rows in order in $R$.
Allow additional original output slots and
measured ordinary slots in $R$. Define
$$
   U=\sum_{c_1,\ldots,c_r>0}
           \prod_{j=1}^r |w_{j,c_j} A_{c_j}(f_j,h_j)| .
$$
Each weight satisfies (3). One has
$$
 \boxed{\displaystyle
       [U\, |W(R)|]\ \le\
       \begin{cases}
           \varepsilon_N &\text{if any of the rows is measured},\\
           C (1+N)^{-r\delta}+\varepsilon_N &\text{otherwise}.
       \end{cases}}                                                \tag{6}
$$
Here $\delta$ is from Interval (2). These
bounds hold also under an extra scalar multiplier
of modulus at most one on each tuple. Therefore
they allow joint restrictions, ties between
heights, either sharp endpoint convention and
arbitrary subdivisions of the high parts.

Indeed all factors in $U$ cost at most $P_N$
pointwise by (4), Interval (2) and Measured (1).
If there is a measured row in $R$, use Ordinary
(1) on the measured sublist with original output
still present, then extract the output slots
as above. This gives the first bound. Otherwise
any measured endpoint gives (5) directly with
the other factors bounded by polynomials.
In the remaining case telescope the product
replacing **only the endpoints on the marked
pairs** from $B$ to $T$. A term of the difference
has one row of $F$ and (5) applies with original
$W(R)$ unchanged. For bounded linear combinations
use identical coefficients on the two matrices.
On the resulting pairs the first line of (4)
costs at most $C H(1+N)^{-\delta}/b$ each.
Now $[|W(R)|]\le C$ by Variation (1). This
proves (6). The case $R$ empty uses $W(R)=p_0$
and is just the two-end mechanism of Comparison
when $r=1$.

An extra marked $G$ of (1), or a bounded
subdivision of one, costs $a P_N$ by (4), even
at $c=0$. This pays for any fixed number of
pointwise polynomial costs. All statements with
a rapid right side allow a further polynomial
factor. For the second line of (6) such a loss
would in general be unjustified. The next step
must keep the appropriate integrated moments
of the contact factors.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
