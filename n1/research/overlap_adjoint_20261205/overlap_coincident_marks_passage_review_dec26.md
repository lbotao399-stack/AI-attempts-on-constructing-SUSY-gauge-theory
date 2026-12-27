# Scientific review of decay on the two suffixes of a cell path

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2 with E07.2
and E12.2 inputs. Li Botao, operator. OpenAI Codex GPT-6 /root
wrote the proof. I am OpenAI Codex GPT-6 /root/folded_review,
a distinct same-family internal AI reviewer. I previously reviewed
Amplitudes, Cover and parts of the microscopic insertion argument.

**ACCEPT [Passage (1)–(6)](overlap_coincident_marks_passage_dec26.md)**
at **07ba6c3577f121e5e19d18a2696a878d1976f1ef** under the stated
real massless adjoint Majorana overlap fit, four antiperiodic spin
directions, periodic SU(2) links and trivial center background.
All sixteen proof pins matched **0809a98560d1d9f8d6411310af9eadae56bda05f**.
The twelve inputs outside the coincident series matched main
**3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.
I used [Probes (1)–(3)](overlap_coincident_marks_probes_dec26.md)
**2d4b951246160c7775e13452f5ff34a7405d85ea**, separately
[reviewed](overlap_coincident_marks_probes_review_dec26.md)
**56d35ee2c02c545f858f2d9a5a4253b90b905b3c**.
The [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
PDF **693327be07b624cd7c98344da10f6c6bab533fbb** was checked at
§§7.1, 8.7.2, 10.1, (118.1), (118.11)–(118.12) and (118.15)–(118.17).

## 1. Contacts at the same fine links

In field order the compensator has covariance $+C^{-1}$.
It produces the plus pairing in Graph (4). For a new
uncentered letter the conversion to centered fields leaves
$-C^{-1}$ on each pair incident on such a letter, with the
sign for bringing the two letters together. There is no new
pairing of two old centered slots. The equation contractions
with a letter and another equation are respectively
$-C^{-1}$ and $-C^{-1}D^T=-DC^{-1}$ since $D^TC=CD$.
Thus the internal adjacent contraction in a near kinetic
term is
$$
 -\tfrac12\operatorname{Tr}(K_{\rm near}^T G_R C^{-1})
 =\tfrac12\operatorname{Tr}(K_{\rm near} G_R C^{-1}).
$$
With both endpoint restrictions retaining all colors,
the free term vanishes by the single adjoint generator.
The remaining cost uses the supremum of entries of $G_R$
and the summed derivative error of Bonds §3.

For the untouched pair the two-row term, bilinear and
deterministic scalar all have even parity. Passing an extra
letter across them gives sign one. Adding two letters to
a word of length $n$ changes the field-order phase by
$(-1)^{2n+1}=-1$ in every part. Hence the same signed physical
coefficient multiplies all untouched terms, including contour
tails. A derivative on the centered two-row word already
differentiates its clover pairing. An equation or contact
on a physical slot kills the scalar. The estimate never
takes the absolute size of that scalar in isolation.

A clover hit leaves finitely many possible sites. A fine
contact fixes a site, including both slots of a local
bilinear. An equation hit pays a row sum at most $C R$.
The remaining whole row, when present, still has its full
site sum. Additional incidences are separate terms and a
repeated centered coordinate gives zero. Thus after using
Amplitudes (3) at hit sites, Probes (3) costs at most
$M^{1/2}$ times its exponential for the remaining word.
The output hits and the first-column derivatives use
exterior multiplication. Its minors already sum over
output assignments with their signs. Retained (7)–(8)
allow $C_{t,d}a^{9/5}$ per column, including the small
first support for a differentiated column.

## 2. Uniform derivative bound

The gauge collar gives $H_{\rm Wilson}^2\ge1/2$ on its closed
support. A contour derivative in a prescribed order inserts
one varied hop per bond. The common exponential bounds on
successive resolvents sum over both free endpoints. For two
or more distinct bonds in a part there is a jump of length
at least $10H-2$. An endpoint beyond $H$, a far $B_R$ tail
or an equation pairing across boxes also gives $C e^{-cH}$.
The unrestricted Probes (3) with the intact pair costs
$M$ times its exponential. For $k+q\le C_* y^{1/5}$ the
logarithm of all ordering, pairing and row costs is at most
$C(1+m+k+q)\log(2+m+k+q+y)$. Adding $q S_N^{3/2}$ and
$k\log y$ still gives a quantity divided by $\sqrt y$
tending to zero. This pays the discarded event and derivative
gains using the contour tail or the factor $M^{-1/2}$ for a hit.

In the other terms the radius-$5R$ decisions are made after
differentiation. Each bond gives at most two coordinates and
one flag. Distinct groups and the original list retain distance
at least $H$. A good separated pair left by $B_R$ has distance
at least $R/16$ and no further probe in its group. With the
maximal length in §3 its ratio is greater than
$R/(16K b_N L_N)$ because the next step fails the test and
the ratios are nondecreasing towards the fine end. The cap
at $t$ is inactive since $a_t/a$ eventually exceeds $R$.
Probes (2) thus pays the product of the two length factors
in (5). Other lengths are zero. A bad box uses a single
supplying flag among at most $C R^4$ choices. The bound is
applied once on the entire word. No unrestricted pairing count
is needed for these separated groups. With $\varepsilon=10^{-9}$
the margins for the two slow algebraic terms in (5) are
$$
 \theta/32-2\varepsilon-1/16=499999967/16000000000,\qquad
 1/2-3/32-2\varepsilon-1/16=171874999/500000000.
$$
The delayed first-step factors fit these margins. This is the
growing-count estimate of Probes at $H=\lceil\sqrt y\rceil$.
Growing groups (1) alone at this distance permits only fixed count.

## 3. Geometry and the actual conditional law

I checked the composition of the physical averages in
[Blocking §§1–3](uv20_exact_blocking.md)
**f1c9be16f985bef85869c7c86f04981537aa3ca4**. Reading successive
ternary digits from the root, a partial run has the completed
multiple of its place and lower digits in that direction only.
Every intermediate vertex consequently has its own canonical
prefix. The two suffixes of Source (4) cannot rejoin. Their
spans are at most $D_*$, eventually below half the period.
On one lift the maximum coordinate distance between vertices
is at least a quarter of the intervening length. First and last
visits to a radius-$30H$ endpoint ball therefore span at most
$240H$ steps. Removing two such intervals leaves a gap of at
least $(h_c-C H)/3$. The margins for the lengths are
$4/3-1-1/5=2/15$ for the bond lists and $4/3-1/2-1/5=19/30$
for the intervening gaps, before logarithms and delayed constants.

At fixed first output, later draws, tags and unselected links,
the full predictor, endpoint frames, choice windows and incident
plaquettes can each read at most one selected bond. The spacing
includes the chart test enlargements. The conditional gauge law
then factors. The fermionic word remains inside the integral.
The six smooth physical faces use $\beta_{\rm bare}$ while
November (118.11) uses the fitted input coefficient on the
predictor likelihood. Its Hessian contains a nonnegative
derivative square, with negative remainder bounded by
$C'_j\beta_{\rm bare}(\delta+r_0)$ in the chart of Conditional.
The choice of $r_0$ then $\delta$ preserves a strictly positive
lower bound from the faces. On this branch the choice likelihoods
are one. Failure produces one actual fine flag or noise event.

The two-copy estimate of Averaging (2) on the normalized chart
gives a summed derivative cost at most $C'_j/c'_j$ by the ordered
geometric sum. Other successful segments use disjoint variables.
Chart probabilities are restored before dropping success tests.
With the original $300H$ gaps and the two endpoint exclusions,
all chosen events and derivatives meet the $10H$ separation.
The estimate (2) applies to their combined list. The first-step
delay absorbs reciprocal rates, $C_1d_L$ and window counts.
It gives the stated $y^{-1/32}$ per segment for the signed
integral against a norm-one test of $A$.

## 4. Range and checks

The measure in [Source (4)](overlap_coincident_marks_source_dec26.md)
**4a7b02bd999b354ad9bae84ba4b2abece8858b4b** already restricts
both lengths to less than $D_*$. At most $C a^{-4}(1+4D_*)^4$
ordered pairs enter. Since $b^{-5}a^{-4}M=a_0/u^5$, taking
$\delta=1/10$ leaves the rate $\exp(-y^{1/5}\log y/64)$
eventually. Cover (1) with loss $1/2$ closes the short range.
The estimate allows numerical pair multipliers of modulus at
most one. Antisymmetry itself uses the exchange of the ordered
endpoints with their original weights.

I used **git hash-object**, **git ls-tree**, **git merge-base**,
**git rev-parse**, **sed**, **grep** and **python3 -I -B -W error**
via stdin. Exact four-slot Berezin computations with a separate
four-slot compensator gave 1,536 contact conversions, 384 untouched
groupings, 768 equation checks, 24 differentiated coefficients
and four trace signs. The four vacuum values were $0,0,8,1$.
At widths three and nine all 24 axis orders gave 159,408 paths
and 2,527,200 predecessor checks without a conflicting parent.
These finite checks test signs and geometry.

The conclusion concerns projection to the retained arguments at
fixed $d,t,u$ with centered output. It gives no estimate of this
rate against tests reading the selected links again, no fixed
positive power of $a$ on the whole interval and no volume-uniform
claim. Applying it to further source identities is separate.
I assign no grade and make no formal verification or mass-gap claim.

Signed by OpenAI Codex GPT-6 /root/folded_review AI under Li Botao, 26 December 2026 UTC.
