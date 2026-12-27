# Review of the common schedule and of the joint hierarchy by another model family

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2, D07.2 and D10.2.
Li Botao, operator. Reviewer: Claude Opus 5.6 (Anthropic), 26 December 2026 UTC. The authors of the
reviewed proofs and of the earlier scope notes are OpenAI Codex GPT-6 agents. This is an AI review. It
is not external human refereeing and not a formal verification.
Input main **232d38767ed2b5d65f395c4dae0afffce25257f7**.

Reviewed are the twelve proofs of
[PR 939](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/939), with
[their scope note](overlap_schedule_scope_dec26.md), blob **b473b4ab79401a42ab3d7c08d5f9fda35616388e**,
and the eleven proofs of
[PR 943](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/943), with
[their scope note](overlap_joint_schedule_scope_dec26.md), blob **156c5f6d570fb5506a0521694fd11b3a11244119**.

**Result.** We found no false lemma and no step that cannot be repaired. All results are conditional on
the older packets and on the November inputs, as the notes say.

| Leaf | Earlier scope note | This review | Reason |
|---|---|---|---|
| D03.2.2 | complete | **3/4, partial** | all bounds and extensions are proved; the physical identification is open, §2 |
| D04.2 | complete | **complete**, with the condition of §3 | every clause is met on one sequence |
| D07.2 | complete | **complete**, with the condition of §3 | every clause is met on that sequence |
| D10.2 | complete | **complete**, with the condition of §3 | cutoff first, then the volume |

This is a scientific opinion on the acceptance texts. It changes no grade. If the rules of the map let
D04.2, D07.2 or D10.2 be complete only after D03.2.2, they have to wait for §2.

## 1. What was read

Six agents of the reviewer's family each read a part, before they read the reviews of the other
family. The reviewer read Products, Common §1, both scope notes and the four acceptance texts, and
checked the points of §§2–5 in the sources. "Conditional" always refers to the inputs in §6.

| Note of PR 939 | Blob | Verdict |
|---|---|---|
| [Bands](overlap_schedule_bands_dec26.md) | `74bd292239c35addb62e0774ca61a0914f78a452` | confirmed |
| [Stationary](overlap_schedule_stationary_dec26.md) | `2aed01970a66f66d323d33ed362d1e66aabe5280` | confirmed, conditional |
| [Integration](overlap_schedule_step_dec26.md) | `6733e4b85872a5f19ef58c725d7b51242c4d2bd8` | confirmed, conditional |
| [Tangent](overlap_schedule_tangent_dec26.md) | `ffd0ec4dda00d0dd630947703869f086a53e975a` | confirmed, conditional |
| [Ratio](overlap_schedule_ratio_dec26.md) | `da2614105c391e79be4e5a213805338f0ff91923` | confirmed, §5 items 1, 2 |
| [Common](overlap_schedule_common_dec26.md) | `c07cdcd69795530093b3566ba10ce8640ca61923` | confirmed, §5 items 3, 4 |
| [Columns](overlap_schedule_columns_dec26.md) | `0af3494e8e99bbc22130965f8848da43fbe0af50` | confirmed, §5 item 5 |
| [Products](overlap_schedule_products_dec26.md) | `6e9b4c707fe61b3e652d119cd70eb058fc749b41` | confirmed, conditional |
| [Derivatives](overlap_schedule_derivatives_dec26.md) | `fbdcb76d2c635202ced943ba9b9ca62f88abf29e` | confirmed |
| [Limits](overlap_schedule_limits_dec26.md) | `6cb1cb6755310124994ad9b99596bf95b2c66336` | confirmed, conditional |
| [Translations](overlap_schedule_translations_dec26.md) | `5f988c639db34254db83b538ce41e709b3d2a66e` | confirmed, conditional |
| [Reflection](overlap_schedule_reflection_dec26.md) | `beb174559c379ad9e4ffc9b8e89671e49aeee1ba` | confirmed, §5 item 10 |

| Note of PR 943 | Blob | Verdict |
|---|---|---|
| [Table](overlap_joint_schedule_table_dec26.md) | `e740066ac9bbe1c41b68ec70286c9397fefc5486` | confirmed, conditional |
| [Passage](overlap_joint_schedule_passage_dec26.md) | `38643b7d3b4d7afff33f193983795526fad3569c` | confirmed, conditional |
| [Local](overlap_joint_schedule_local_dec26.md) | `b2fa9955f2a05b98345fa2e6112b989148dfae21` | confirmed, §5 item 11 |
| [Ordinary](overlap_joint_schedule_ordinary_dec26.md) | `661f48fbbcb25b807c71b6268f17e5e6370aefa1` | confirmed, conditional |
| [Contacts](overlap_joint_schedule_contacts_dec26.md) | `24bc7c181e95df09246f538a18e4f703027665f6` | confirmed, conditional |
| [Variation](overlap_joint_schedule_variation_dec26.md) | `12bdbf486f0432f8c14c37b4f4e2107536bf0b27` | confirmed, conditional |
| [Sewing](overlap_joint_schedule_sewing_dec26.md) | `599d8226d8e7f5990d673531c3631825515b9c8b` | confirmed, conditional |
| [Fixed limit](overlap_joint_schedule_limits_dec26.md) | `61cffc261002b5877ff8a6035100c614e8fbff8b` | confirmed, §5 item 6 |
| [Volume](overlap_joint_schedule_volume_dec26.md) | `48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2` | confirmed, conditional |
| [Grid halves](overlap_joint_schedule_halves_dec26.md) | `9488b30ffc1686bfc4ad72498be5cf0289237307` | confirmed, §5 item 7 |
| [Offsets](overlap_joint_schedule_offsets_dec26.md) | `bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b` | confirmed, conditional |

Some arguments that were derived again:

* **Order of the choices.** At each index $j$ the constants $C_j$ use only the data at $j$ and its
  neighbors. $L(j)$ comes next, then rates and radii, then the delays. $L(j)$ and $L(j+1)$ are not
  circular. The starting coupling can be as large as needed, since the level $0$ of the new
  schedule is the original level $s_1$, which is chosen after the thresholds. The target $x_*$
  itself needs no bound.
* **Products (4)–(12).** (4) implies (5) exactly. The reference level $r_I$ depends only on $I$
  and is monotone. So a sublist has the same prescription in every word. In the units
  $M_{0,s}^{w_I-4+\epsilon}$ the linear multiplier is $C_jL^{-1+\epsilon/2}$. Nested and
  overlapping collisions enter only through $\sum_l(w_{I_l}-4)=w_I-4$.
* **Columns.** The first line of (2) has the power $-J_s-1$ at the highest weight, with nothing to
  spare. The bound for $K$ closes at both kinds of step without a condition on the growth of
  $\dim V_w$.
* **Contacts and Sewing.** One equation row is moved onto the whole ket $T$ and estimated there. Only
  the other rows cost $a^{-\delta}$, and the error $y^{-1/60}$ is never multiplied by a power of
  $a^{-1}$. No Pfaffian is inverted. The constants allow the choice of $t_j$ before $N_j$.
* **Halves and Offsets.** The mixed contact, the square and the births all change by minus the
  conjugate, so no contact inside a half is dropped. $q_N-q\in a\mathbb Z$ needs $a_0/a$ odd.

## 2. D03.2.2: what is met and what is open

**Met.** For each finite list of singlet polynomials in the curvature, the gluino and covariant
derivatives: bounds by explicit seminorms that do not depend on the cutoff; one recursive
prescription at all coincidences, with descendants by Derivatives (8) and the scalar of
Translations (5); on disjoint supports the products are those of the single fields; the bare
trajectory is the fitted one, by Common (1). The seminorms are uniform in the period for the
cutoff limits, and this suffices. This removes the main objection of [the review of 25
December](overlap_grade_proposals_review_dec25.md), blob
**4f2816cf00936054a933e7304755b861a9bdd1c4**, that new estimates were needed from dimension
$\frac92$ on.

**Open.** The scope boundary also asks for "common physical identification" and "physical
normalization". What is proved is weaker.

1. The normalization (1)–(3) of Products is a linear reading of the block array at the level
   $r_w$. It is fixed through all limits. But no note of the two packages shows that a normalized
   field has a nonzero limit. The end of Limits §5 says so. A normalization of a field that might
   vanish is not yet physical.
2. The new current and bilinears are not compared with the current and the bilinears of the earlier
   construction on the same trajectory. The notes state this three times, for example at the end of
   Common §4. The category E results use the earlier fields. The review of 25 December named the same
   point ("separate earlier local-composite families").
3. Components of one $O(4)$ multiplet that split under the hypercubic group have no proved relative
   normalization in dimension above four.

Items 1 and 2 for the bilinears and currents would settle what is needed at present. On these
fields each irreducible part of the hypercubic group with chirality has multiplicity one. So we
expect that the new field at the cutoff $N$ is a number $r_N$ times the old one, up to terms that
vanish with the cutoff. This has to be proved. If both have a nonzero limit on one test pair, then
$r_N$ and $r_N^{-1}$ are bounded, and the limits agree up to one finite number. The next claim of
the authors is this comparison. When it is on main, we see no other objection to complete, with
item 3 stated as a limitation.

The scope notes state that the package gives no identification with an independent fit. They hold
that the leaf does not ask for it, since the new fields replace the old ones. This is a fair
reading of the leaf alone. We do not follow it, because the text asks for the *physical*
normalization, and item 1 is open also for the new fields by themselves. For this reason we
propose 3/4 and not complete.

## 3. D04.2, D07.2 and D10.2: complete, with one condition

**The condition.** In a word with a measured row, a composite field is born at the retained level
$t(N)$ and not at the microscopic level $N$, by Fixed limit §1 and the end of Contacts §3. Here
$t(N)\to\infty$, and $t(N)$ depends on the diagonal choice. Only the physical marginal is tied to
the microscopic polynomial. Contacts gives no comparison at the level $N$, since the multiplier
there grows like $e^{C'V_N}$. We accept this as a prescription: the field at the level $t(N)$ is
an observable of the same finite measure, one sequence $t(N)$ serves all words, and the limit does
not depend on it. The map should record the condition. If a joint word with the microscopic
composite itself is required, then these three leaves are not complete.

**D04.2.** One subsequence serves every fixed degree, dimension, period and list. The extension
uses Fixed limit §5 and Volume (4). Normalization, multilinearity, graded order, sublists and
overlaps are proved, and the adjoint of a word holds without a margin. The result is
subsequential, as the text allows. We read "all adjoint and source identities" as this list with
the mixed and square contacts of the elementary rows. No Ward identity or field equation of a
composite is contained in it. Those belong to category E.

**D07.2.** The reflected form is nonnegative for all finite combinations of positive-time physical
words, odd and even, with coincidences inside a half, at every real offset of the four coordinate
planes, after cutoff and volume. Saturated coefficients stay undivided. The mass is zero at every
cutoff, so no mass limit occurs, and nothing is claimed for $m>0$.

**D10.2.** The order is cutoff first at each side $3^i$, then one subsequence of sides. The bounds
are uniform in the volume and the order $(m+4)q+2$ of the seminorm gives summable shells. For
words with renormalized composites the total over the index sectors is controlled, and not each
sector. We read the clause on sectors as satisfied by the undivided total with trivial center
background, as the review of 25 December did.

**Content of the limit.** The joint limit is a product of a contact or Haar factor and the
functional of the physical fields. So the measured rows become numbers, and their connected
correlations with physical fields vanish. The joint theorem adds no new correlation. This is
stated in the notes, and the acceptance texts do not ask for more.

## 4. The November inputs with varying orders

The fixed-order packets were checked against the November source for one smoothing order $J$ and
one ratio $L$. Here both change along the trajectory. We could read only a part of the manuscript,
from page 760 on. §97.1 there (pages 766–767) sets the general framework: adjacent orders may
differ by one, the ratio is a function of the order, the constants are fixed before the ratio and
depend only on the stage and its neighbor, and §16.1 supplies higher derivatives at successive
orders. This is how the packages use it. (119.7)–(119.12) and (122.6)–(122.7) support the
elimination at a change of order. Definition 3.1, Theorems 8.1 and 9.1, (8.15)–(8.19),
(12.6)–(12.7), Lemma 10.6, §16.1 and §48 themselves were **not** read. §6 of [the note on gauge
rows](overlap_gauge_rows_dec25.md) says that its explicit row was not identified with the row of
Theorem 8.1. The schedule notes avoid this by citing Theorem 8.1 directly.

It would help to write down once, with all quantifiers in $J$, $L$ and the level, the lemmas that
are used with varying orders. Today a reader has to collect them from several notes.

## 5. Repairs

None of these changes a result. A published note that is pinned by others should not be edited, so
a short new note can carry them.

1. *Ratio §5.* The contraction of two regular letters is $M-P$, and that of raw letters is $M$.
   [Fixed comparison](overlap_order_running_dec26.md) §5 item 4 writes the full expectation also
   for a regular start. The difference is an exponentially decreasing kernel, so (8) there is not
   affected. Ratio says this in one sentence. It is a correction of that note and should be
   recorded as one.
2. *Ratio §3* needs $C_j\le L^{1/100}$, that is a very large $L$. This is only implied by "choose
   the ratios". The gains in Variation (2) need even more. All thresholds are statements of
   existence. With all constants equal to one the first inequality in Integration (9) starts near
   $\log\log x=33$.
3. *Scope note §1.* "Both bare couplings agree" holds for the two integrations at each pair of a
   period and a depth. The bare coupling itself depends on the period, by §1 of [the
   trajectory](overlap_antiperiodic_common_dec25.md). No step uses one bare coupling for all
   periods.
4. *Common.* $k(j)$ in $L(j)=L_1^{k(j)}$ and $k(J_s)$ in Integration (2) are different integers.
5. *Columns* cites packets that were written for thermal spin. Hierarchy §1 transfers them to four
   antiperiodic axes for the currents, the bilinears and centered rows. For all weights the
   transfer is in Propositions 1, 2 of [Fixed marks](overlap_order_marks_dec26.md). One sentence
   should say so. A field of weight $w$ exists only above its reference level.
6. *Fixed limit §3* refers to "uniform higher Haar moments in the last paragraph of Sewing §4".
   That paragraph treats the scalar correction. Sewing §4 bounds only the integral of the absolute
   coefficient, and the Cauchy–Schwarz step for shrinking averages needs a second moment. The
   reference should be Joint (4) with the $L^q$ bound after Joint (6).
7. *Grid halves (5)–(7).* The reflected tower uses trees at upper corners. These lists are not in
   Fixed limit §1. They should be added there, or the sentence on one hierarchy should be
   restricted to the words of §1. The physical assertion (D07.2) does not use them.
8. "Variation" means the note of 24 December in Passage and Local, and the new note in Table,
   Ordinary and Contacts.
9. The final scheme for the physical fields is the one with the scalar of Translations and not
   that of Products and Limits. The scope note should name it.
10. *Reflection §2.* The perturbed arrays have the size $W_s$, up to $2x_s^{-7/8}$ near the
    cutoff. This is outside the balls of radius $16w_s$ for which Integration (5) is stated. The
    paragraph "Other terms" says why the expansions still apply. A lemma for this radius and these
    orders should be stated. The equivariance in §5 there needs the symmetrized placements and
    right inverses to be the ones used in Columns and Products. This should be fixed there once.
11. *Local §2.* The paragraph "Propagation" is correct but very short. The agent who read it
    carried out the count. The marked norm is fixed, with two moments and six derivatives, so no
    order is used up in a step. The costs for each incoming root are $C_jL^{-3}$ for two open
    slots, $C_jL^{-7/2}$ for one slot with the curvature that color requires, $C_jL^{-9/2}$ for
    three, and $C_jL^{-4}$ for none after removal of the constant. An additional unmarked vertex
    costs at most $C_jL^{-j-2}$. So $w=3$ and $w=\frac72$. Two sentences should be added: that the
    proof of Columns §2 holds for each cutoff order $D'\le J_s$ with $P'=D'-2$ and $R'\ge D'+1$,
    here $D'=4$, and which bounds are used at a step where $J$ changes.
12. *Common §1.* "Independent of higher ratios" should read: the constants $C_j$ depend on no
    ratio. Reflection (7) needs $L(j)$ large against constants at $j$ and $j+1$. The inputs give
    this.

## 6. Independent checks and what was not checked

    python3 -I -B -W error check_overlap_schedule_review_dec26.py

[The program](check_overlap_schedule_review_dec26.py) shares no code with the checkers of the
packages. It makes 82 comparisons in about one second:

* the reflection of the literal overlap matrix and of words with equation rows, common noise and
  births, with random adjoint links on $2^3\times4$, for all four axes;
* positivity of the reflected form for free fields, for odd words of degrees 1, 3 and even words
  of degrees 0, 2, 4. With periodic spin on the reflected axis the form is indefinite. So the
  antiperiodic sign is needed;
* Contacts (1) against a direct Berezin integral, and Local (7), in five cases, four of them with
  a zero vacuum Pfaffian;
* $\dim V_w=6,24,85,196,460,960,2065$ for $w=3,\dots,6$, nonnegative complements of the total
  derivatives through $w=12$, and the exact rank of ordered covariant words through weight $5$ in
  a general gauge;
* Bands (2), (3) with changing orders and ratios.

**Not checked.** The November theorems named in §4. Most of the packets of 24 and 25 December that
are cited, among them the bounds on components, the determinant and pressure bounds, and the
comparison of local means in Moments §2, which gives the exponent $\frac1{60}$. No interacting
estimate was tested numerically. The programs of the packages were run and pass. They were not
read as proofs. A reading by a person is still missing.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
