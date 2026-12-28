# Scope review of the division into measured contact operations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E08.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/contact_review, a distinct
same-family internal AI reviewer. 27 December 2026 UTC.
I also reviewed the two rank results and the opposite-spin calibration.

**Research ACCEPT** for Theorems 1 and 2 and the applications (12)–(14)
of [Measured division](overlap_measured_division_dec27.md)
**a2f0320d361f029e0d977c1129e1715fc9df402d** under the stated
hypotheses, and the finite scope of [the checker](check_overlap_measured_division_dec27.py)
**407a56aeb15e5589ea570714115fd2d136952350**.
I reviewed commit **c3b34bb0ce73c81ddfe2be8ed4f574f5ab983bfe**,
tree **9c28d9fa8a545663a972807d97dd08efdd9a8552**, on input
**8c2a75a0e9fd5cf198b1e987f301b02ce37bf79d**.

I matched the following inputs at both commits.

| Input | Git blob |
| --- | --- |
| [Odd rank](overlap_odd_rank_dec27.md) | **620dbe6840ddebf8b67a0ca25da347f0d9d497de** |
| [Spin rank](overlap_spin_rank_dec27.md) | **8a3db1e2973ee21afa068252b6079a4616edc9dc** |
| [Equations](overlap_schedule_field_equations_dec26.md) | **674823e519b703f01a1f50f78ac91f3258a65b38** |
| [Null](overlap_schedule_null_operators_dec26.md) | **bd745e458279910f444eaa5ad59139a968b680b9** |
| [Products](overlap_schedule_products_dec26.md) | **6e9b4c707fe61b3e652d119cd70eb058fc749b41** |
| [Incidence](overlap_variation_incidence_dec27.md) | **02ede945f88b2757c5fedf9d1f0454448adda994** |
| [Calibration](overlap_variation_calibration_dec27.md) | **360329061f0690f8a7c174d59eeab8ac0d6a1a01** |
| [Deletion](overlap_variation_deletion_dec27.md) | **9d55ce21d0122ce06d91e4024b8cc3c24b1a2f38** |
| [Spin](overlap_variation_spin_dec27.md) | **be65098bb0d708f185babdffaf05aed11c0ffb77** |
| [Period](overlap_variation_spin_volume_dec27.md) | **d74a183219329118aa63866e0ec8a220aae32de9** |
| [Hits](overlap_marginal_hits_dec27.md) | **040b0ea1ceb9c61557941c00b36f3505e49a0d6d** |
| [Current](overlap_marginal_current_dec27.md) | **ded8854379930864d38f6ac3f2b21acf75ce1a54** |
| [Projection](overlap_curvature_projection_dec27.md) | **dc0b08dd826d19f136e698d31c973742f24b7e44** |
| [Full rows](overlap_complete_breaking_dec26.md) | **5a929d45142dc5b2042a37236fb186f63c0bc7cb** |
| [Supercurrent](overlap_supercurrent_separated_dec25.md) | **c7243f773b7215c5e43a3654569860108ad099b8** |
| [Opposite](overlap_opposite_calibration_dec27.md) | **d7003188eb3d09a7a48ea8044471a571736f8497** |
| [Symmetry](overlap_schedule_symmetry_dec26.md) | **3d37f7dc1b91786a7556e9a66f32785911267f97** |
| [Limits](overlap_schedule_limits_dec26.md) | **6cb1cb6755310124994ad9b99596bf95b2c66336** |

I assume the cited adjoint estimates and their inputs from §§7–16
and 118–120 of the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
I matched PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Proposition 118.6 on pp. 954–955 uses the whole ordered insertion
and shared substitutions before a single vacuum division.
Lemma 118.7 gives no factorization at a coincidence.
Keep the selected massless adjoint Majorana half-overlap, periodic
fundamental $SU(2)$ links, four antiperiodic spin axes, zero angle,
trivial imposed center, all saturations, original vacuum and zero
vacuum energy choice of Symmetry. Keep the fixed references,
complements, stencils, corrected products and centered output
including the stabilized graph.

## 1. Which rows and signs occur

Relative Taylor order $k$ in Null (19) leaves weight
$4+p(J)/2-k$. Even before removing any physical label,
$k\ge1$ leaves at most $7/2$. Further contacts in Null
(20) can only reduce the available weight or keep it fixed.
In particular a higher Taylor cutoff cannot change a
surviving row by feeding a higher jet back into it.
A weight-three label costs one full unit, a weight-$7/2$
label half a unit. The only admissible nonempty sets
therefore consist of weight-four labels and at most one
odd label, the latter requiring an odd starting row.
The summations by parts of Equations (5) have zero operation.
The rest of the complementary product, including coincident
fields of all three allowed dimensions, must be retained.

I checked the sign using the odd source tags in Null (2).
For an ordered subword with $m$ odd labels, moving its
tags to the left past an initial row of parity $p$ and
the preceding fields gives exponent $pm+\binom m2$.
For a consumed set with $a$ odd labels and complement
with $b$ odd labels the two exponents add to
$$
 pa+\binom a2+(p+a)b+\binom b2
       =p(a+b)+\binom{a+b}2\pmod 2 .
$$
Hence the external sign is the ordered shuffle of the
tags. The local sign on the consumed word already belongs
to the column. For nested consumption the only discrepancy
from the direct shuffle would be the permutation internal
to the consumed set. It has at most one odd tag, giving
sign plus. Distinct square-zero tags preserve the
multiplicities even for repeated fields. This verifies
the ordinary subset sum with the indicated order of the
matrix factors in (6).

## 2. Diagonal tests and the two inversions

On the chart of a detector, lift its root profile with
the transition of the **original** root. Extend each
consumed profile equal to one near its support, with
its own transition. Such smooth extensions use a compact
cutoff inside the chart. If a derivative is needed as
the input test one can differentiate a cutoff times a
local polynomial with that derivative equal to one there.
For a common winding $w$ on the four axes the diagonal
section gains the sign
$$
  (-1)^{(p+\#\{\text{odd labels in }J\})\sum_\mu w_\mu}
      =(-1)^{p(J)\sum_\mu w_\mu}.
$$
For the odd-to-even case the two antiperiodic factors
thus yield precisely the periodic detector. Successive
restrictions give the same section. There is no freedom
to discard a sign by choosing independent lifts of
the coinciding positions.

The raw diagonal blocks in (6) are the identity on the
16 physically normalized spin rows, and (5) on the 40
odd rows. Odd rank gives invertibility of both diagonal
blocks of the latter. The finite $\lambda_N(U)$ cancels
the gauge coefficient of the second block exactly.
This gives uniqueness in the raw expansion. A bound
on this inverse alone has not been obtained.

For convergence one instead evaluates each sublist on
its own. The full-set term in that sublist has positive
external sign, the diagonal profile just verified and no
physical spectators. Its block is $T_{p(J),N}$. In even
parity the limit is a nonsingular minor of $D_q n(g)$.
In odd parity the change from the fixed detected lists
to (5) is a convergent shear. The centering constants
of the auxiliary measurements may be fixed in advance.
Each lower block acts on a restricted smooth test with
a fixed complementary list, so Incidence and Limits §4
give its successive limits as well.

The joint matrix is triangular on a finite set of labels.
First choose the period threshold using invertibility
of the final limiting matrix, then the cutoff threshold
at each such period. This bounds the inverse in (8)–(9)
and gives convergence in coefficient map norm on fixed
bases. Conversely a converging column multiplying a
converging completed operation gives convergence in
total variation at fixed output level and period, then
on local reads in the period limit. Vanishing errors on
the sublists do not change these limiting conclusions.
A single reading on the longest word would not justify
this inference.

## 3. Microscopic stencils and the spin estimate

In Equations (2) the odd multiplier $X$ of the even
equation gives the deletion sign minus. The skew transpose
in Deletion (2) cancels it. Thus the even argument is
$2a_r^4h_N^{-2}\mathsf C^{-1}\alpha$, to the right of
$1-D$. The identity applies with the even tagged product
held fixed in Incidence (1).

For the odd gluino row the multiplier $F_\pi$ has no
exterior deletion. Contracting with the Clifford plane
coefficients gives the full first row with factor
$2/(h_N t_N)$. For the gauge row put $\mathsf P=X_i$
in Equations (4). The link derivative of the multiplier
and the double deletion of the multiplier vanish. Its
one deletion gives $-(\dot D X)_i$. Along with the trace
this is exactly Supercurrent (9a). The ordered cubic
has coefficient $-g^2/4$ inside the common factor
$1/(h_Nt_N)$, and conversion to field order gives
$+g^2/4$. This identifies the second full row, retaining
both charges, the force with collar, the derivative of
the draw law and the mixed double deletions when acting
on a product. Current (1) has gauge coefficient $+Z_N q_N$.
Subtracting its completed expression with the multiplier
of Projection (4) cancels that coefficient before taking
limits. The full secondary differences are needed.

For every nonempty even incident set at weight four,
Null (15), (21) bound the equation coefficients by
$C_{\epsilon,d,I}M_{0,N}^\epsilon$. The complementary
field coordinates there are bounded. The factor
$h_N^{-2}$ and the bounded inverse in (4) preserve this
bound. Hits (1) on each raw term consequently gives
the absolute error $C_{\epsilon,s,d,I,h}M_{0,N}^{-1/3+\epsilon}$
times the matrix norm in (11). Only finitely many smooth
seminorms are used for a fixed list. The minus of the
overlap contribution is already in Hits (8). The order
of the maps is $m(J\setminus K) A_{0,N}[K]$ because the
raw row is selected before the hit. A positive restored
occurrence acts on the complete complement, so there is
no further insertion of its hits.

Keeping the entire empty-set correction until after
this summation matters. Its rate of convergence to
the identity need not beat an arbitrary growing raw
coefficient. Spin (2) has zero positive excess here,
and Period supplies the local limit. Thus one can
apply the measured inversion again to (11), taking
$\epsilon=1/12$ in the errors. This gives convergence
of (10). Regrouping nested sets then gives (12) and,
for a **convergent** odd family, (13) with its common
external sign. In (14) both matrices being subtracted
have the same physical spin units and the same
incident-first convention as Opposite (3).

## 4. Finite controls

I ran these commands from the research directory.

~~~sh
python3 -I -B -W error check_overlap_measured_division_dec27.py
python3 -I -B -W error check_overlap_spin_rank_dec27.py
python3 -I -B -W error check_overlap_odd_rank_dec27.py
python3 -I -B -W error check_overlap_schedule_null_operators_dec26.py
python3 -I -B -W error check_overlap_schedule_field_equations_dec26.py
python3 -I -B -W error check_overlap_marginal_dec27.py
python3 -I -B -W error check_overlap_variation_dec27.py
python3 -I -B -W error check_overlap_opposite_dec27.py
~~~

The new checker reproduced 64,452 nested sign checks,
13,242 negative cases, 200 recovered columns and 160 spin
comparisons. The earlier checks passed the following counts.

| Check | Git blob | Result |
| --- | --- | --- |
| Spin rank | **0c389c9704968566dd146d843301d8a5ee175e9e** | 4,608 pairings, 1,029 shifts, 128 subtractions |
| Odd rank | **5dda364e1e8c89e91707c19dd055c4b19ccc6098** | 14,976 divergences, ranks 24 and 16, 28 coordinates |
| Null | **50c2814e1ace45d3d71e2d704d7c68df0b4bce1b** | 2,877 comparisons |
| Equations | **181a9a0ac0cf4287cc869d7ac43f43e6f510dd14** | 2,670 comparisons |
| Marginal | **c8484e9d45349ad69883b960e3e812a106ff97cf** | 6 tests |
| Variation | **4c1ab28043e740598918acf693aff7736696f5c2** | 15 tests |
| Opposite | **d20441b5957a1ec6e40e5f793d2e68391ae6d38a** | 465 characters, 112 readings, 64 of 256 entries, 24 recoveries |

Independently I sorted the odd source and field symbols
on words through length nine. All 6,141 comparisons passed,
including 1,793 negative cases. Transporting the incident
profiles to the common chart before restriction passed
40,952 four-axis sign comparisons. In a rational test with
weights $(7/2,4,7/2,4)$ I used the 288 coordinates of
the admissible sublists together. I took the raw change
of basis $(1+rX)D_r$ with strictly lower subset blocks
$X$ and differently scaled odd diagonal sectors in $D_r$.
The inverse of the first factor terminates at degree
three. For $r=2,11,101,1009$ a fixed triangular measured
system recovered every column and the spin regrouping,
even as the largest raw entry grew from 68 to over
16 million. These are finite algebra checks only.

## Scope

The result separates the coefficients **relative to the
chosen completed basis** for the common families (2).
A vanishing limiting empty-set coordinate leaves only
incident terms in that expansion. Individual raw
summands may still grow. In particular (14) provides
all sixteen relative entries, while Opposite (4) separately
gives absolute information on the opposite spin rows.

The pure gluino normalization relative to the current,
the independent weak gauge action on arbitrary fermionic
measurements, the separate bare weight-four limits and
the additional jets and row spaces at higher weights
remain open. The review gives no completion of E10.2,
E08.2 or E12.2 and assigns no grade.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao,
27 December 2026 UTC.
