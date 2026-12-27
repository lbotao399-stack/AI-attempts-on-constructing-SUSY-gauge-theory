# Local density of separated words in every energy norm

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

* [Norm (1)–(7)](overlap_diagonal_density_norm_dec26.md)
  **9aa07406d81c0526053dc4e3a9777ad3fe560c8b**.
* [Arrays (1)–(5)](overlap_diagonal_density_arrays_dec26.md)
  **4dace7fba8eb17b58343330b2ca7e011e584a432**.
* [Outer (1)–(4) and §4](overlap_full_action_outer_dec26.md)
  **f6e016a76ac6be44a09e20404bb25294e8abe6dc**.
* [Positive energy (1)–(6)](overlap_full_action_cone_dec26.md)
  **bcb145815c642316efb7af87b585df84a3adaf51**.
* [Products §§1–5, (1)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Limits §§1–5, (1)–(11)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Generation §1, Theorems 1–2 and Corollary 2](overlap_schedule_generation_dec26.md)
  **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.

## 1. Statement

Use the selected common four-space functional of Outer
on the massless adjoint Majorana overlap, four antiperiodic
spin axes, periodic SU(2) links, trivial center background,
all saturated coefficients and the one original vacuum.
The limit at fixed period precedes the period limit.
Keep the original translation-corrected polynomial
prescription, including the scalar terms. In Outer (1)
take the positive time half and suppress its direction
on the classes $[\,\cdot\,]$. Let $H$ be the nonnegative
time generator of Outer §1.

**Theorem.** Let $T$ be a completed product of $n$
polynomial fields on a compact smooth joint test with
all its projected supports in an open set $\mathcal U$
of compact closure in positive time. Let $W_i$ be
finitely many completed products on compact smooth
joint tests in positive time with supports at positive
distances from $\mathcal U$. The identity is allowed.
For each nonnegative integer $k$ and $\epsilon>0$
there is a finite linear combination $E$ of the identity
and products of at most $n$ single fields on pairwise
disjoint compact supports in $\mathcal U$ such that
$$
        \max_i\|(1+H)^k[\, (T-E) W_i\,]\|<\epsilon .
                                                                    \tag{1}
$$
For homogeneous $T$ one may keep its parity. The
dimension of a replacement field need not be below
that of each original field. The claim holds also
in any oriented coordinate half with its corresponding
generator.

## 2. Continuity and induction

First take $k=0$. For fixed length and fixed fields
the map from the joint test of $T$ to $[TW_i]$ is
continuous. Indeed the squared norm pairs two
copies of that test and the exterior tests in the
distribution of Limits §4 and Translations §3.
By finite partitions and the Fourier construction
there, finite sums of tensor products suffice for
the test of $T$, with single-position cutoffs inside
$\mathcal U$. The induction below will keep the
exterior test fixed.

For later use, Norm (2) holds also for a joint test
of an exterior product. For exterior tensors its
constant is bounded by a fixed constant times the
product of finitely many $C^r$ norms of the profiles,
for a fixed $r$. To see this, normalize the profiles
to unit norm at the orders of Limits (2)–(8) and
Translations §3 for **all** exterior sublists. The
geometry in Norm remains fixed. Multilinearity gives
the claimed product on scaling back, also for terms
where the numerical change uses a proper subset.
The constants are independent of $q$. Use the Fourier
series on a finite cover by product boxes in the
exterior region. For $p$ positions, $pr+4p+2$
integrations by parts in the largest frequency
coordinate suffice since the sum of
$(1+|\nu|)^{-4p-2}$ over $\nu\in\mathbb Z^{4p}$
converges. At fixed $q$ the series converges to
$[X_oW_i]$ by distributional continuity. The triangle
inequality gives the same bound uniform in $q$.
Here it matters that the coefficients of $X_o$ were
fixed independently of the exterior. One may first
fix them on the shrinking group alone by Norm §4
and then use the identical cutoff subsequences for
every fixed exterior tensor. Only the original
hierarchy is needed for their pairings.

We induct on $n$ for arbitrary such exterior lists.
Lengths zero and one are immediate, including a
linear combination of one-field columns. Suppose
a tensor product has its labels partitioned into
at least two nonempty groups with disjoint compact
supports between groups. Choose smaller open
neighborhoods of the groups inside $\mathcal U$,
with pairwise disjoint compact closures. By
Products §§4–5 and Translations (5), the completed
product is the ordered product of the completed
groups with the sign for the required permutation.
Apply the induction hypothesis to the first group
in its neighborhood, keeping the other groups and
each $W_i$ in the exterior. Then do this for the
next group with all previously chosen terms in its
exterior. At each step the family is finite. Given
an error budget, divide it among the steps, at
each step dividing again by one plus the sum of
the absolute values of the coefficients already
fixed. This bounds the sum of the errors in (1).
Lengths add to at most $n$ and the support
neighborhoods keep the replacements disjoint.
This establishes (1) in the disconnected case
using only lengths strictly below $n$.

## 3. Connected configurations

Use a smooth partition at the lattice of spacing $a_q$
of a large interior level. For example take a
nonnegative compact function $\chi$ positive on a
neighborhood of the unit cube centered at zero,
and divide it by the sum of its integer translates.
Call the resulting function $\varphi$ and take
$A>0$ with $\operatorname{supp}\varphi\subset B(0,A)$.
Then for each original test factor $f_i$,
$$
 f_i(x)=\sum_{\substack{u\in\Lambda_q\\\mathrm{lattice\ sites}}}
       f_i(x)\varphi((x-u)/a_q) .
                                                                    \tag{2}
$$
Only finitely many sites occur. Apply (2) to the
test **before** any indicated test derivatives.
Thus the differentiated partitions still give the
original product exactly, including all counterterms.
For sufficiently large $q$ the balls used lie inside
one compact part of $\mathcal U$.

Join two labels if their centers are at distance at
most $(2A+1)a_q$. For a disconnected graph different
components have supports at distance at least $a_q$,
and §2 applies at this fixed $q$. In a connected
graph each center is within $(n-1)(2A+1)a_q$ of
the first center $o$. Hence the number of such tuples
is bounded by $CM^4$, $M=a_0/a_q$. Indeed the first
center has at most $CM^4$ choices on the fixed compact
set and every other displacement in units of $a_q$
belongs to a fixed finite lattice ball. All shapes
in the coordinates $x=o+a_q y$,
$$
    f_i(o+a_q y)\,\varphi\big(y-(u_i-o)/a_q\big),
$$
have bounded derivatives of each required fixed order.
Choose the extra balls of Arrays §1 outside this
common rescaled ball. The enlarged balls still lie
in a compact part of $\mathcal U$ for large $q$.

For one such tuple let $T_o$ denote its original
completed product, with the tuple understood in
the notation. Write Norm (7) as
$$
          X_o=M^{4-w_{\mathbf n}}T_o+Y_o,\qquad
          T_o=-M^{w_{\mathbf n}-4}Y_o+M^{w_{\mathbf n}-4}X_o .
                                                                    \tag{3}
$$
Here $w_{\mathbf n}$ is the top in Arrays (1), including
test derivatives. In any term of $Y_o$ each correction
uses a disjoint nonempty subset of the original
variables. A numerical correction deletes that subset.
A field correction replaces it by one field on a
separate support. The remaining original positions
carry **their entire completed subproduct**. Thus a
term with fewer than $n$ occurrences is covered by
induction. A term of length $n$ must have replaced
at least one singleton by a separate field. Since
$n\ge2$ this is a disconnected product as in §2,
including when every label was replaced.

The last term of (3), summed over connected tuples,
has norm beside every $W_i$ bounded by
$$
 \begin{aligned}
 C M^4 M^{w_{\mathbf n}-4} M^{-\varpi_{\mathbf n}-1/2}
   &=C M^{w_{\mathbf n}-\varpi_{\mathbf n}-1/2}
     \le C M^{-1/2}
 \end{aligned}                                                      \tag{4}
$$
by Norm (2) and Arrays (1). This counts all partial
diagonals too. No punctured-neighborhood convergence
or estimate on individual limiting counterterms
enters (4). Choose $q$ first so that (4) fits the
error budget. Only then approximate the finitely
many terms of $Y_o$ and the disconnected tuples
of (2), with their fixed coefficients. This proves
(1) for $k=0$.

## 4. Energy graph norms

Choose $t>0$ so small that translating $\overline{\mathcal U}$
and all exterior supports backwards in time by $t$
keeps them in the open positive half. Apply the
$k=0$ theorem to those translated products in
the translated neighborhood. Shift the resulting
approximants forward by $t$. By Outer §1 the error
vectors have acquired the factor $e^{-tH}$. The
functional calculus gives
$$
       \|(1+H)^k e^{-tH}\|
            \le \sup_{\lambda\ge0}(1+\lambda)^k e^{-t\lambda}
            <\infty .
$$
Use the original error budget divided by this
constant. This proves (1) for $k$ and simultaneously
for all smaller powers. Taking successively $k\to\infty$
and $\epsilon\to0$ gives convergence in every fixed
energy graph norm along one sequence. The common
translation of (2) at the start of the grid argument
is undone using the translation-invariant hierarchy.
Proper signed permutations give the other oriented
coordinate halves. $\square$

**Corollary.** For every such direction the projection
$P_a$ onto the old current-multiplet space of Outer
§2 is the identity on $\mathcal H^a$. In fact (1)
with $W_1=1$ gives density of all separated words.
Generation Theorem 2(b) and Corollary 2 identify
their closed span with the image of that old space
on the selected sequence. Moreover the separated
classes are dense in $D((1+H)^k)$ in its graph norm.
To see this, heat-shift a vector in that domain by
$t\downarrow0$. For fixed $t$, approximate the
unshifted vector in ordinary norm by separated
classes and shift those forward, using the last
display. All claims concern the polynomial form.
There is no density assertion here for a larger
form containing independent measured observations.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
