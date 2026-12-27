# Scientific review of local density in the energy graph norms

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I also reviewed Arrays.

**ACCEPT [Local (1)–(4) and Corollary](overlap_diagonal_density_local_dec26.md)**
at **35515869cc1bde938293cc00fcd9a11ad9090df2**
under the stated hypotheses. All eight inputs match disk
and **c5114f2d5dc21cadfabb91ec592983757134ded8**.
Seven besides [Norm (1)–(7)](overlap_diagonal_density_norm_dec26.md)
**9aa07406d81c0526053dc4e3a9777ad3fe560c8b**
match **53e9312c23ee9b748f704a03a4afda2c50c617e6**.
The six besides Norm and [Arrays (1)–(5)](overlap_diagonal_density_arrays_dec26.md)
**4dace7fba8eb17b58343330b2ca7e011e584a432**
match main **29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.

I used the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955,
and (126.22) on p. 1038. The donor transfers a whole
ordered product and separates source sites in (126.22).
The coincident estimates use the adjoint inputs.
Keep the massless adjoint Majorana overlap with spin
antiperiodic on all axes, periodic SU(2) links, trivial
center background and one vacuum for all saturations.
Take the cutoff limit at each fixed period before
the selected period limit.

## 1. Joint tests and simultaneous exterior products

Use [Limits §4, (8)–(10)](overlap_schedule_limits_dec26.md)
**6cb1cb6755310124994ad9b99596bf95b2c66336**
and [Translations (5)–(10)](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e**.
On a fixed compact support the reflected squared
norm is a continuous pairing on two copies of the
joint test, antilinear on the reflected one.
Approximate the interior test by finite tensor sums
first, in the common seminorm for the finite list.
Localize in product boxes with their single-position
cutoffs strictly inside the given neighborhoods.

For an exterior of $p>0$ positions take the maximum
derivative requirement $r$ over all its sublists,
including its numerical corrections. On tensor
profiles the constants in Norm (2) are then bounded
by the product of the $C^r$ norms times a fixed
constant. Each original slot is used once even if
a proper subset gives a number. For frequencies
$\nu\in\mathbb Z^{4p}$, integration by parts
$pr+4p+2$ times gives net decay
$(1+|\nu|)^{-4p-2}$ after the tensor norms.
For integer maximum norm $l\ge1$ the shell count is
$$
 (2l+1)^{4p}-(2l-1)^{4p}\le8p(2l+1)^{4p-1}.
$$
This gives an absolutely summable bound in class
norm, uniform in the shrinking level $q$ apart from
the factor in Norm (2). At fixed $q$ continuity
identifies the sum. The shrinking coefficients were
selected independently of the exterior. All fixed
tensor tests retain their original limits on these
subsequences. For the empty exterior use Norm directly.

Across disjoint compact groups the diagonal
subtractions of [Products §§4–5](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41**
and Translations (5) vanish. This factors the
product prescription. No factorization of its
expectation is used. Bring the next active group
to the front by its graded sign, decomposing into
homogeneous terms. Its exterior consists of the
earlier approximants term by term, the later
groups and each original exterior. These are
finitely many permitted completed products.
If $C$ is the sum of absolute coefficients
already chosen and $m$ the number of groups,
an accuracy $\epsilon/(m(1+C))$ at this step
costs at most $\epsilon C/(m(1+C))$ after
recombination. This estimates each telescoping
difference without a continuity assumption on
multiplying a small vector by an unbounded field.
Each current group is shorter than the full list.
Disjoint smaller neighborhoods keep the combined
length at most $n$ and preserve the support gaps.

## 2. The connected part

Insert the partition before differentiation.
The derivatives of the sum of partition factors
of each positive order vanish. Thus the Leibniz
terms recombine also in diagonal restrictions.
For radius $A$ in Local §3 and spacing $a_q$,
a path has at most $n-1$ edges from the first
center to another one. The possible relative
positions in lattice units therefore number at most
$$
 \big(2\lceil(n-1)(2A+1)\rceil+1\big)^{4(n-1)} .
$$
Only the first center costs $C M^4$, where
$M=a_0/a_q$. Radial enlargement by any fixed
multiple of $a_q$ fits the compact interior
margin eventually. Differentiating $f_i(o+a_q y)$
costs a factor $a_q$ for each derivative in $y$.
The original physical profile derivatives were
already counted in Arrays (1).

Norm (7) gives the positive leading coefficient
$M^{4-w_{\mathbf n}}$, with $w_{\mathbf n}$
the full assigned top from Arrays (1). In any
other term let $J$ range over the nonempty
replacement blocks. Write $e_J=1$ for a field
and $e_J=0$ for a number. The number of
occurrences lost is
$$
 \sum_{\substack{J\\\mathrm{replacement\ blocks}}}(|J|-e_J).
$$
It vanishes exactly when every replacement is
a singleton field. At least one such field then
lies in a separate ball. Since $n\ge2$ this gives
the disconnected case, also when no original
label survives. Otherwise the length decreases.
Every surviving original sublist keeps all
its own contacts. By Norm (2) the error after
inverting the leading coefficient and summing
the connected tuples costs at most
$$
 C M^{4+w_{\mathbf n}-4-\varpi_{\mathbf n}-1/2}
 \le C M^{-1/2},
$$
since the tuning top $\varpi_{\mathbf n}$ is at
least $w_{\mathbf n}$ in either parity. This
also covers a negative assigned top. Choose $q$
before dividing the remaining error among the
finite replacements, whose coefficients need
no uniform bound as $q$ increases.

## 3. Heat shifts and the range of the projection

Choose $t>0$ below the least time of the compact
neighborhood closure and all nonempty exterior
supports. Work on the jointly translated tests.
Only the forward shift acts on classes, as
$e^{-tH}$ by [Outer §1](overlap_full_action_outer_dec26.md)
**f6e016a76ac6be44a09e20404bb25294e8abe6dc**,
where $H\ge0$ is the time generator. There is
no inverse heat operator. For integer $k\ge0$
the logarithmic derivative in the spectral
variable $\lambda$ is $k/(1+\lambda)-t$, so
$$
 \sup_{\lambda\ge0}(1+\lambda)^k e^{-t\lambda}
   =\begin{cases}
       1 & k\le t,\\
       (k/t)^k e^{t-k}& k>t.
     \end{cases}
$$
The return shift preserves all support gaps.
One sequence with $k$ increasing and errors
decreasing to zero works for every fixed smaller
power by monotonicity in $k$.

With exterior $1$ the theorem gives ordinary
density in the whole polynomial form. Apply
[Generation Theorem 2(b) and Corollary 2](overlap_schedule_generation_dec26.md)
**702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**
only to the separated span. This proves
$P_a=1$ for the old projection of Outer §2.
Forward shifts preserve that span. For a vector
in $D((1+H)^k)$ heat regularization tends to
the vector in graph norm by dominated convergence.
At fixed $t$ approximate its input in ordinary
norm and use the displayed bound, as in
[Positive energy §3](overlap_full_action_cone_dec26.md)
**bcb145815c642316efb7af87b585df84a3adaf51**.
This proves the core assertion for the linear
span. Proper signed axes transport the argument.
The identity of $P_a$ concerns the polynomial
space. It says nothing about the rank of the
projection onto zero energy.

## 4. Checks and scope

I used **git rev-parse**, **git hash-object**,
**git merge-base**, **sed**, **rg**,
**python3 -I -B -W error** and
**python3.13 -I -B -W error**.
[Schedule](check_overlap_schedule_dec26.py)
**622ade08b9a5405a1f8c9ebf5dc216ad551d5d27**
passed 13 tests, [Forward cone](check_overlap_forward_cone_dec26.py)
**4377c8aba6b0bf5f65904aa55f74778d73c84b96**
passed and [Full action](check_overlap_full_action_dec26.py)
**f5cb0ce1b19e16584200b835afeeafb0175ecb51**
passed 16 tests.

Independent checks on ordered tuples of two
through four points of $\{0,2\}^4$ at edge
threshold three gave 57,488 connected and
12,400 disconnected graphs. In 201,075
parity-compatible replacements through six
labels, 195,743 decreased length and 5,332
retained length with a separate occurrence.
Of 55,980 scaling cases, 23,029 attained the
last exponent of Local (4). Charging $M^4$
for every center lost decay in all 55,980.
I checked 242 exterior budgets, 2,128 Fourier
shell bounds and 37,191 signs of the heat
multiplier derivative relative to its maximum.

These finite checks establish no analytic limit.
The conclusion gives no density result for
independent measured observations, new real-time
field bound, infrared charge limit, extremality
or spectral gap. No grade. This is internal
AI review without external human refereeing
or formal verification.

Signed by OpenAI Codex GPT-6 /root/folded_review AI under Li Botao, 26 December 2026 UTC.
