# A single sequence of microscopic boundary insertions for all compact products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November inputs including the profile and support
estimates of Proposition 118.6 and Lemma 118.7 on pp. 954–955,
and the cited adjoint estimates. The donor's (126.22) on
pp. 1038–1040 uses separation. Only the adjoint Products
prescription will be used at coincident arguments.

* [Preparation (1)–(5)](overlap_diagonal_density_preparation_dec26.md)
  **59f7c62b3400cafc12ae0f1d2e9b168c651ef0bb**.
* [Products §§1–5, (1)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Limits §§1–5, (1)–(11)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Short §§1–3, (1)–(4), (8), Lemma 1](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.
* [Selection §§1–2](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.
* [Boundary selection §§1–4](np-D12-central-sector-selection-boundary-dec27.md)
  **b9eca4d02f930e260e222476bee81e28c995c7cc**.
* [Sectors §§1, 4, (1a), (2)–(6) and Theorems 1–5](overlap_schedule_sectors_dec26.md)
  **6796a9758621aeedf3eb7ae0f3dc992f681d19de**.

## 1. The order of the choices

Keep the same zero-energy-density selection for
the massless SU(2) adjoint Majorana overlap with
periodic links, spin antiperiodic on all axes,
trivial center background and every saturated
term. Use Preparation (1)–(5). In particular
$\lambda_*$ is chosen after all required good
sets have been imposed. Write $\omega_{d,N}$
for the finite normalized joint polynomial
prescription of Products and Translations
at period $d$ and cutoff depth $N$ of the
selected schedule. Use the one original vacuum
denominator throughout. Write $\omega_d$ for
the cutoff limit and $\omega$ for the period
limit. For an input $E$ use the corresponding
physical column directions and joint profiles
at each stage.

Fix the positive-time box and the even finite
linear combinations $W_j$ of separated low
words in Preparation (3). Use the same coefficients
on their physical columns at every cutoff.
If a limiting one-point number occurs, include
it explicitly as a fixed scalar. Choose $t_j$
increasing to infinity, for instance $t_j=3j$
in the fixed length units with the interior
time tests at stage $j$ confined to $[-j,j]$.
Let
$$
        F_j=T_{t_j e_4}W_j,\qquad
        A_j(E)=(\Theta F_j)\, E\, F_j .
$$
Here $\Theta$ denotes the prescribed conjugation,
reflection of the profiles and reversal on the
list. At finite period take the same lifted tests,
once the period contains all these sets with
margins. No finite-cutoff positivity for reflection
about an arbitrary plane is used.

**Theorem.** There are increasing periods $d_j$
and depths $N_j$ from the original common choices,
independent of the individual interior test, with
$d_j/t_j\to\infty$, such that
$$
       \boxed{\displaystyle
          \lim_{j\to\infty}\omega_{d_j,N_j}(A_j(E))
                            =\omega_{\lambda_*}(E) .}               \tag{1}
$$
This holds on all compact joint tests of every
fixed finite polynomial list, including the
empty list. More precisely one first chooses
$d_j$ from the sequence of **cutoff limits** and
only then takes $N_j$ past a sufficient threshold
at that period. The ordinary iterated limit at
each fixed $j$ is always the one of Selection.
The additional limit $j\to\infty$ sends the two
insertions away. No arbitrary simultaneous
cutoff-volume limit is asserted.

## 2. Orders of the test norms

For a fixed interior list of $p\ge1$ labels and
maximum top $\Delta$ we need an order of test
derivatives **independent of the number of fields
in $W_j$**. Put
$$
 \Delta'=\max(7/2,\Delta),\quad
 D=\max(5,4+\lceil p\max(\Delta'-4,0)\rceil),
 \quad r_0=D+1+\lceil\Delta'\rceil,\quad
 r=pr_0+4p+2 .
                                                                    \tag{2}
$$
For a fixed compact interior box and a fixed $j$
with the margins of §1, there is a bound
$C_{j,d}\|\Phi\|_{C^r}$ on
$\omega_{d,N}(A_j(T(\Phi)))$ uniformly at
sufficiently large depth for the given large
period. Here $T(\Phi)$ denotes the interior
list with joint test $\Phi$. At the cutoff
limits there is the bound $C_j\|\Phi\|_{C^r}$
uniform in all sufficiently large selected
periods. Constants can depend also on the fixed
list and box. For the empty list only ordinary
scalar convergence is needed.

*Proof of the bounds.* For each pair of
summands of the boundary words, use one
group for the whole interior product and
**one group per exterior field**. At this
fixed stage the minimum distance between
groups is positive, possibly small. All
supports, including their enlargements for
the fixed translation cell, fit in one
sufficiently large allowed cell of Limits
§3 for all large periods. Every group has
at most $p$ fields of tops at most $\Delta'$.
The number of groups may depend on $j$.

By Products §5 all multi-label starting terms
that meet different groups vanish. The evaluated
arrays across groups run by (5) of Products.
The single-group estimates use $D+1$ derivatives
per position by Products §1 with these $p,\Delta'$.
Across groups the sums in Limits (3)–(6) use
only the evaluated costs, with no further test
derivatives. This applies also to a cell with
the other cells left empty. At level zero,
Limits (6) and the unweighted finite terminal
integration give the bound at fixed period,
allowing its extensive constant, above the
period-dependent onset. At the cutoff limit
Limits (8) gives the volume-independent bound.
The orders are unchanged by increasing the
number of groups. For agreement with the
full-list prescription at that period, take
the onset also beyond every reference needed
for the full list.

The scalar change of Translations (5) factors
across these groups. Its coefficients are
bounded on each individual sublist by the
connected identity there and §3 of that note,
using the same fixed cell enlargement. On an
interior sublist at most $p$ labels occur, on
an exterior sublist just one. For the separate
test derivatives on a column allow
$\lceil\Delta'\rceil$ more derivatives as in
Short §1 and Limits §4. Thus the interior
tensor bound uses $r_0$ per position in (2),
regardless of the exterior length. The fixed
boundary profile costs and the finite sums
at this stage are included in the constants.
Finally use the Fourier expansion of Limits §4
on the interior positions only, with cutoffs
preserving the gaps. This gives exactly $r$ of
(2) at both stages. $\square$

## 3. One sequence for the complete interior family

Enumerate the finite interior basis lists with
compact integer boxes exhausting their supports.
Allow all fixed tops, independent columns, profile
derivatives and the identity. The repetitions of
a box can be taken in any order, provided every
fixed pair of list and box is eventually included
at every subsequent stage. At stage $j$ use the
first $j$ entries of the enumeration, omitting
for this stage those with boxes outside
$[-j,j]^4$. The empty test is included at every
stage.

For a given pair use the unit ball of smooth
joint tests supported in its box in the
$C^{r+1}$ norm. This ball is totally bounded
in $C^r$ by Arzelà–Ascoli. For fixed $j$ the
cutoff limits converge pointwise on these tests
to the period limit by Limits (9) and Translations
(7). Their uniform bound in §2 and a finite net
from the ball give uniform convergence there.
Choose the next selected $d_j>j t_j$ large enough
for all geometric requirements and for error
less than $2^{-j}$ on each of these finitely
many balls. At that fixed period use the other
bound in §2 and the corresponding pointwise
cutoff convergence. Another finite net gives a
common increasing choice of $N_j$ with additional
error less than $2^{-j}$ on those balls.
Thresholds for the boundary words, including
their full-list references, are imposed at this
step. Neither net has to be uniform in $j$.

Consequently for a fixed interior list and box
and all sufficiently large $j$ we have
$$
 \left|\omega_{d_j,N_j}(A_j(T(\Phi)))-
                      \omega(A_j(T(\Phi)))\right|
                  \le 2^{1-j}\|\Phi\|_{C^{r+1}} .
                                                                    \tag{3}
$$
Here $r$ is fixed for the pair, so the right
side vanishes for **every** smooth compact test
in the box. Using an order increasing with the
boundary degree would not give this inference.
Now apply Preparation (4). Linearity gives (1)
on all the specified products and the empty test
gives limit one.

This constructs one family of interior correlation
limits with distant insertions in the original
normalized integrals. It keeps the chosen cutoff
and period sequences as the source of the limits.
It does not change the finite-volume action or
establish convergence to the selected phase
without the insertions. No independent measurement
read, unbounded electric generator or nontrivial
center background is included in (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
