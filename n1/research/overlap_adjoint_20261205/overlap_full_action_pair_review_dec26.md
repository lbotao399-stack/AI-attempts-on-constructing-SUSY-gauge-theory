# Scientific review of the shell and the tuned field pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08, D09,
E12.2, E14.2, F05 and F06. Li Botao, operator.
OpenAI Codex GPT-6 /root wrote the proof. I am OpenAI Codex
GPT-6 /root/folded_review, a distinct same-family internal AI
reviewer. I also reviewed Flux and parts of the preceding
current and microscopic marks work.

**ACCEPT [Pair (1)–(7)](overlap_full_action_pair_dec26.md)**
at **e4f397474e36df99d9ca7162955a1160ef5e2816**, conditional
on its cited estimates. All ten local pins matched main
**8fe34ccf818e7750409273e3bd343a27caa83c1f**. I used the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for one
ordered insertion with the prescribed support margins.
Keep the common massless adjoint Majorana overlap trajectory,
four antiperiodic spin axes, periodic SU(2) links and trivial
center background. Use one original vacuum including all
saturated terms. Dimensions, number of profiles and spectator
orders are fixed before the large interior levels are taken.

## 1. The two tuning equations

At level $q$ with spacing $a_q$, use the full profile
coordinates of [Short §§1–3](overlap_schedule_short_distance_dec26.md)
**405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**. The inverse
of $E_q$ in Short (8)–(9) costs $P_q^C$ and respects the
filtration by dimension plus derivative order. For a profile
$\varphi_o(x)=\varphi((x-o)/a_q)$ and multi-index $\gamma$,
$$
       a_q^{|\gamma|}\partial^\gamma\varphi_o
                  =(\partial^\gamma\varphi)_o .
$$
Thus these are finite combinations in the single-label
space of [Generation (3)](overlap_schedule_generation_dec26.md)
**702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1** with fixed
shapes. The lower columns are unchanged when higher ones
are included by [Columns (4), (6)](overlap_schedule_columns_dec26.md)
**0af3494e8e99bbc22130965f8848da43fbe0af50**. In (6)
a contribution from $(w,\gamma)$ to $(w',\alpha)$ requires
$w'+|\alpha|\le w+|\gamma|$.

Write $w$ for the second top, $w_0$ for the first lowest
weight, $\varpi$ for the output top and $\epsilon=1/100$.
The first tuning space through $w_0-1$ is empty. This keeps
the entire first field, including any stress component of
weight three. For the second solve Generation Lemma 3 on
the **sum** through order $w-1$. Lower summands can have
nonzero readings there. The linear system on that subspace
is invertible by the single-field part of the lemma. With
the admissible unit-integral shape $\psi_2$ fixed, neither
its matrix nor its right side uses the first input.
The solution $d_2$ costs $P_q^C$. In particular one need
not assume the free lower readings of that sum vanish.

Write $\theta_1,\theta_2,\theta_{12}$ for Pair (3).
Each exceeds its tuning order by $1-\epsilon$ or
$1-3\epsilon$, in the range of Generation Lemma 1.
Since $w_0+w-\varpi=3$ in both rows,
$$
 \begin{aligned}
   \theta_1+\theta_2-\theta_{12}&=2+\epsilon,\\
   (\theta_1-\epsilon/2)+(\theta_2-\epsilon/2)
                      -(\theta_{12}-\epsilon/2)&=2+\epsilon/2 .
 \end{aligned}
$$
The first line bounds the bilinear forcing after reanchoring
at the single root. The step from $s+1$ to $s$ loses at most
$L_{s+1}^{\theta_1+\theta_2}\le P_q^C$ in passing to
$M_{s,q}=a_s/a_q$ by [Common §§1–2](overlap_schedule_common_dec26.md)
**c07cdcd69795530093b3566ba10ce8640ca61923** and
[Step §§1–2](overlap_schedule_step_dec26.md)
**6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
The remaining tuning equation has bilinear data and the
same linear inverse argument, now through $\varpi$. The
subtraction $F$ with both tags enters alone. Its profile
need not be separated from the second input.

## 2. Filled estimate and scalars

The second line above gives the weight inequality below
$q$. At and above $q$, Short Lemma 1(a) has growth power
$c_w=\varpi-4+1/2$ with the common bound $\varpi\ge5$.
For a singleton and for $F$, respectively, the powers
of $M_{q,s}$ after Generation (18) are
$$
            c_w-(\varpi+1)=-9/2,\qquad
            c_w-2(\varpi+1)=-\varpi-11/2 .
$$
Short Lemma 1(b) is needed only on the actual separated
pairs. In particular no two-support decay is needed for
$F$. The one-group estimate (19) therefore holds with its
spare power. Several groups have the same fixed separation
and at most two tags per group. Their cover pays the step
cost and the change to the fixed scalar weight in (20).

[Products §§2–4](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41** removes each
single-field scalar once, including the one internal to $F$.
The remaining extracted pair scalar is $N_{12}$. The
coefficient of the ordered product in source order has
sign minus for two odd fields. Conversion back applies
also to the two-tag subtraction and scalar.
[Reflection (13)–(14)](overlap_schedule_reflection_dec26.md)
**beb174559c379ad9e4ffc9b8e89671e49aeee1ba** keeps these
choices consistent on the reflected copies. With two
occupied cells for the squared norm the chessboard bound
gives the square of the per-cell estimate. Thus the norm
has exponent $-\theta_{12}+\epsilon/2=-\varpi-1+7\epsilon/2$.

The one-label bound for the means with the Products
subtractions follows directly from the filled proof of
Short (11) with one label. There are no pair scalars
within a cell, and $29/10-14/5=1/10$ is the spare power
below $q$. This step requires no translation of the
uncorrected mean. At each fixed $q$ the finite-basis
choices have convergent subsequences first in cutoff
and then in period, preserving the selected functional.

## 3. Centering before translation

In field order set $Y=U_2-D$ as in Pair (7). Subtracting
the estimate with the empty word times $\omega(W)$ removes
$N_{12}$. For the centered terms the remaining identity is
$$
 \omega^{\rm c}(\overline U_1\,\overline Y-B_o;W)
                 =\omega^{\rm c}(U_1Y-F;W).
$$
Indeed $B_o$ contains both $-\omega(U_1)\overline Y$
and $-\omega(Y)\overline U_1$. Only even inputs supply
nonzero means. These terms retain the prescribed parity
and top. Translate the centered expressions with these
coefficients fixed at the origin, using
[Translations (1), (5)](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e**. On separated
arguments the changes of individual scalar prescriptions
cancel under centering.

For uniformity use [Limits §§1, 4 and (8)](overlap_schedule_limits_dec26.md)
**6cb1cb6755310124994ad9b99596bf95b2c66336** with the
extension of Short §1. At fixed $q$ the differences are
continuous multilinear forms of the tests on their fixed
compact supports. Their normalization uses a fixed power
of $P_q$ for the given dimensions and margins. An interior
bound from Baire gives a bound near zero by differences
in every argument, as in [Lower generation §5](overlap_cubic_generation_dec26.md)
**24f73b8d3d96abf7bcd961073323e04b9f25583e**.
Finite compact covers suffice for the translated tests.

I used **git rev-parse**, **git hash-object**, **sed**, **rg**
and **python3 -I -B -W error**. The exponent, tuning and
window tests in the [Generation checker](check_overlap_schedule_generation_dec26.py)
**474d50924866cfcbecd01d72961a24d4e23261e9** passed 13,918,
96 and 3 comparisons respectively. Independent rational
tests covered 383 top choices through second dimension 100
and 128 exterior centering examples. Omitting the mean
terms failed in 93. All 31 nonzero odd-odd products detected
the source interchange sign. These are finite checks only.

Pair (2) controls a connected remainder. The next step
must retain $A_{1,z}D_{2,z}$ with the original first field
and return the centered single terms to fixed physical
coordinates. No coincident identity, full charge domain,
mass gap or grade change follows here. This is internal AI
review without external human review or formal verification.

Signed by OpenAI Codex GPT-6 /root/folded_review AI under Li Botao, 26 December 2026 UTC.
