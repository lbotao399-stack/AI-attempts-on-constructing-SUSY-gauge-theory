# Scientific review of the reflected norm for shrinking products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. I also reviewed Inverse.

**ACCEPT [Norm §§1–4](overlap_diagonal_density_norm_dec26.md)**
at **9aa07406d81c0526053dc4e3a9777ad3fe560c8b**
under the stated assumptions. I checked the seven inputs
at main **29a709ab6e9cd10685fbbfb433c75c18d7d22df0**
and [Arrays (1)–(5)](overlap_diagonal_density_arrays_dec26.md)
**4dace7fba8eb17b58343330b2ca7e011e584a432**.
All eight match disk and
**53e9312c23ee9b748f704a03a4afda2c50c617e6**.
I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955 and
(126.22)–(126.25) on pp. 1038–1040. The separation
at distinct source sites in (126.22) leaves the
coincident estimates dependent on the adjoint inputs.

## 1. Scalar extraction and transport

Use the common massless adjoint Majorana overlap
with four antiperiodic spin axes, periodic SU(2)
links, trivial center background, all saturations
and one vacuum denominator. Use the fixed tensor
profiles of Norm §1 with the indicated margins.
The entire exterior product counts as one group.

I checked the revised scalar argument against
[Products §§2–5](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
The original starting subtraction keeps its own
support, short predicate and Taylor center. Through
the output at $q$ use the usual summable remainders.
Below $q$, the original pending terms cost a finite
sum by counting roots within the enlarged compact box
and paying the fourth power of the cover size by
spare cover. The new outputs have a single ancestor
and finite bounds by Arrays (3) at these finitely
many levels. This separates the two placements.
No equality of their individual scalar extractions
is needed, even for a singleton.

In the exponent $N_I$ contains the original negative
subtraction as well as the actual output. It is even
if nonzero. Subtracting these numbers therefore commutes
with transfer and cancels the whole remaining scalar
on the shrinking group before taking absolute values.
A mixed source set cannot occur in this subtraction.
For the signs in [Reflection (13)–(14)](overlap_schedule_reflection_dec26.md)
**beb174559c379ad9e4ffc9b8e89671e49aeee1ba**
a correcting block with $k$ odd sources carries one
occurrence of parity $k\bmod2$. Transport to source
order and then reverse the list. The internal factor is
$$
 \mathrm i^{-k}\mathrm i^{k\bmod2}(-1)^{k(k-1)/2}=1.
$$
Thus the reversed scalar is the conjugate. Between
blocks the permutation sign uses their original odd
counts modulo two. This applies to the whole ordered
monomial, including an even scalar replacing two odd
sources. The zero-source term stays fixed.

## 2. Filled weights

Use [Limits (2)–(6)](overlap_schedule_limits_dec26.md)
**6cb1cb6755310124994ad9b99596bf95b2c66336**
and [Generation (18)–(20)](overlap_schedule_generation_dec26.md)
**702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.
For a partition of one shrinking subset into $m\ge2$
parts the excess of the sum of the lower exponents
over the full one is at least
$$
 m(b+5/8)-(b+9/8)\ge b+1/8 .
$$
The other factors multiply exactly. In the shrinking
group $\rho^{|I|}M^{\kappa/4}\le c_*M^{-3\kappa/4}$.
For $s<q$ the remaining weight times the decay costs
at most $M_{\max(s,l_0),q}^{-1/8}$. For $s\ge q$
the remaining factor is $M_{q,s}^{-|I|}$. Before
the root move spare cover pays for possible cells.
Afterwards each ancestor sees boundedly many cells.
The exterior uses Limits (3), including its internal
coincidences. In particular the set sums are inside
the root supremum. By [Short (1)–(2)](overlap_schedule_short_distance_dec26.md)
**405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**
the factor $P_q M^{-3\kappa/4}$ is bounded, also
when $s+1=q$. Above that step
$M_{q,s}^{1/4}M_{q,s+1}^{-1}\le1$.

A mixed term sees a contributing descendant in each
of its $m$ groups. The separated traversal in Products
(10) therefore gives the lower bound on the cover
uniformly in the number of cells. The factor at a
single step costs at most $L^{Cm}$ including $q-1$.
For scalar extraction directly at the fixed weights,
a crossing of $q$ costs at most
$$
 M_{l_0,q}^{Cm}M_{q,s+1}^{Cm}=M_{l_0,s+1}^{Cm}.
$$
The factor $\rho$ cancels. The condition on $l_0$
absorbs either price and $4(1+C_jL)(1+p_s)$ with
half the gain. The linear term counts the $L^4$
children of a mixed input. In the nonlinear sum
every substituted occurrence consumes at least one
original variable. The per-site bound still uses at
most $p$ occurrences, and the input weights dominate
the union weight. No further choice of $m$ groups
follows the rooted sum. Small $r_*,c_*$ close the
induction and the finitely many remaining steps.
The scalar root count costs $d^4a_0^{-4}M_{0,s}^4$,
summable against the remaining exponential. Reflection
(10) supplies the integrated vacuum bound.

## 3. Extraction and limits

In every contributing partition the fixed weights
dominate the weight of the full list. Per cell the
shrinking cost is
$$
 \rho^{-n}M_{l_0,q}^{-\theta_{\mathbf n}+1/8}
 =c_*^{-n}M_{0,l_0}^{\theta_{\mathbf n}-1/8}
          M^{-\varpi_{\mathbf n}-1/2}
$$
since $n\kappa=1/8$. The exterior and the cost
$\exp(Cd^4)$ add only fixed factors per cell.

At fixed $q,d$ first select converging coefficients
and take the cutoff limit on the finite cell lists,
including vacancies. Reflection positivity is used
at this limit. For a cell word of fixed parity its
reflection and the original occupy two cells. The
four-axis chessboard exponent on the filled estimate
is $2/M_{\rm c}^4$, and the square root leaves one
copy of the per-cell bound. Then select in period
at fixed $q$ on the same limiting hierarchy. This
uses the order of limits of [Pair §3](overlap_full_action_pair_dec26.md)
**e4f397474e36df99d9ca7162955a1160ef5e2816**.

The numerical exponential of
[Translations (5)–(9)](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e**
factors across the gap. Apply it to the exterior
and its inverse to express the shrinking group in
the corrected hierarchy. Each nonconstant term
consumes an original subset. With no replacement
or numerical factor, the physical-order conversion
is exactly that of the original completed product.
Its multiplier is positive and equals
$$
 \prod_{\substack{i\in\mathbf n\\\mathrm{labels}}} M^{4-\Delta_i}
                           =M^{4-w_{\mathbf n}} .
$$

## 4. Checks and scope

I used **git hash-object**, **git rev-parse**, **sed**,
**rg**, **python3 -I -B -W error** and
**python3.13 -I -B -W error**. Checks for the
[Schedule](check_overlap_schedule_dec26.py),
[Signs](check_overlap_schedule_sign_dec26.py),
[Joint schedule](check_overlap_joint_schedule_dec26.py)
and [Coincident marks](check_overlap_coincident_marks_dec26.py)
passed. My exact controls covered 127,200 weighted
partitions, 215,880 level bounds, 151,116 changes
of radius, 5,200 reflection factors and 1,996
chessboard exponents. In 240 signed scalar models
the mixed terms survived and premature absolute
values changed all 240 results. Omitting reversal
changed 1,748 reflection factors.

These controls are finite. The norm estimate uses
the cited analytic bounds, a fixed finite exterior
family and the prescribed interior levels. It needs
no uniform bound in $q$ on the individual numbers
removed. It does not by itself prove density or a
spectral gap. No grade.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
