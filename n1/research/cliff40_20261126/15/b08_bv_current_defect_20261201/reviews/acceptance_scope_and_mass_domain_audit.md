# Frozen acceptance, mass domains, and non-overlap audit

1 December 2026 UTC. Human operator: Li Botao. Independent internal AI
reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_new`.
Issue 149, task cliff40-15, PR239. Input:
`38a2fa6955acf2749efdc01bd12a8e0d4ea0123f`.

This audit reads the frozen acceptance. It changes no criterion,
budget, assessed evidence or route status. Mathematical acceptance of
an actual endpoint requires a separate review of its final proof.

## 1. Bounded inventory under the unchanged map

The full input ledger has Git blob
`907edb7ca9bf348b5ca547bb87503470527a657d`; the catalog has Git blob
`795827c01dfa436f5616b120060a1f82bf19c552`.
The full published-tree inventory, not metadata placeholders in
`index-inventory`, was used to identify scientific inputs.

Independent recursive exact-rational traversal finds 86 atomic leaves,
total weight 100, 43 complete Wilson leaves, and 43 incomplete Wilson
leaves. The current Wilson total is

\[
\frac{1011}{25}=40.44.
\]

The weight of a nested leaf is its credit units divided by its immediate
parent's credit divisor. It is not multiplied by its parent's weight
a second time. The incomplete B08 leaves are:

| Existing atom | Exact weight | Required missing statement |
|---|---:|---|
| B08.3.3 | 1/25 | Actual negative numerator at the common lower search side, at every required cutoff |
| B08.3.4 | 1/25 | Actual positive numerator at the paired common upper search side, at every required cutoff |
| B08.3.5 | 2/25 | Actual admissibility and every remaining original per-regulator tuning or residual requirement |
| B08.4 | 1/5 | Compatible interacting trajectory |
| B08.5 | 1/5 | Critical source and locality identification |

The other 38 incomplete leaves are B09, C14–C18, D01–D12, E07–E16,
and F01–F10. Their weights are one or two. The bounded review found no
already available completion of one of those whole atoms that can be
obtained by relabeling the inherited finite-current results. In
particular, E10 requires the continuum renormalized contact statement,
and E15 requires the actual fluctuating-measure result including the
singular strata; the available finite identities do not supply either.

## 2. The exact original cap prescription

The original source is PR75 commit
`437bce05fdfb2d49052d14d78b1ffa0555028145`,
`n1/research/team_20261124/b08/README.md`, Git blob
`9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba`.
Its model paragraph fixes

\[
I=[-\varepsilon,\varepsilon],\qquad \varepsilon=1/2592.
\]

Its Section 2 states:

> **Condition RC.** At period \(N\), coupling \(g\) and separation \(t\),
> a bare mass \(m\in I\) is critical when \(\delta_N(m)\ne0\) and
> \(\mathfrak m_N(m)=0\).

Its mathematical requirements are precisely

\[
m\in I,\qquad \delta_N(m)\ne0,\qquad \mathfrak m_N(m)=0.
\]

The same paragraph prescribes N at least six, three dividing N,
t equal to N/3, coupling squared equal to K0 divided by log N, and
the physical residual condition that N times the original lattice
Ward mass tends to zero. A mass outside I is not an original critical
witness by this definition.

The frozen Wilson clause of B08.2.1 explicitly requires preserving
the original signed mass cap. Its accepted finite regular domains
inside that cap are not extended by assertion. The existing quantitative
current supplier B08.3.6 also explicitly quantifies uniformly over
the cap and its stated regulator range. Neither result is silently
applied at a large positive bare mass.

The original unnormalized Ward identity, however, is stated for every
real bare mass in Lemma 1, and the finite Berezin amplitudes and the
polynomials P and the unnormalized determinant are defined independently
of their quotient. The inherited signed partition theorem, Git blob
`d69be5f68cfd7e2d4b1cea9757565efb5be63d92`, equation (2), gives the same
original normalization for every m greater than minus one and beta at
least one:

\[
Z_N(m,\beta)\ge
\left[\frac{(1+m)^6}{576^4e^3\beta^6}\right]^{N^4}>0.
\]

Thus the raw physical numerator and its normalized product have an
unambiguous continuous extension on such a larger real interval.
This extends neither the definition of an original critical witness
nor a cap-only estimate.

## 3. What the two sign leaves actually require

B08.3.3 requires a strictly negative complete original numerator at
the declared lower side of every required mass-search interval. Its
second clause requires both sides in the same nonempty verified
parameter interval and the same original coupling constraint.
B08.3.4 requires the strictly positive numerator at the paired upper
side on exactly that same declared family. Each needs strict margins
with the cutoff dependence necessary for its stated use.

The scope of B08.3.4 explicitly says that it shares the declared search
data, not the unproved lower sign, with B08.3.3. Therefore proving the
negative side first is not a prerequisite for the positive atom. Nor
does the positive atom require exclusion of all interior determinant
zeros: that actual admissibility obligation belongs to B08.3.5.

The sign clauses do not explicitly require every auxiliary search
side to lie in the small cap. B08.3's retained Wilson text says
verified parameter intervals; the refinement preserves freedom of
the proof method and B08.3.5 retains every remaining original clause.
Consequently the following larger **auxiliary search** is not excluded
by the frozen sign criterion:

\[
[-1/2592,m_N^+],\qquad
3\mid N,\quad N\ge36,\quad \beta_N=4\log N,
\quad g_N^2=1/\log N,
\]

provided the upper mass is actually constructed, the entire original
normalized numerator is continuous on the interval, the same interval
is declared jointly for both pending signs, and its strict sign and
margin are proved for every required N. The original physical fields,
full clover, source normalization, thermal boundary condition and both
independent integrated products must be unchanged.

This reading does not move the original critical window. Even two
opposite signs on the larger interval would only give a numerator zero
somewhere on that interval. B08.3.5 would still have to establish an
admissible original witness, or the accepted controlled residuals,
**inside the original signed cap**, with all unchanged physical
quantifiers. A proof of localization, equivalence of a different
physical prescription, or a complete alternative tuning theorem
cannot be replaced by the existence of a heavy positive endpoint.

The larger interval uses the all-mass normalization theorem and finite
polynomial continuity, not the old cap-only current estimates. Its
possible interior determinant zeros are stated explicitly. Therefore
this construction does not require retracting an already accepted
cap-domain result or pretending that its conditioning theorem holds
throughout the enlarged auxiliary interval.

## 4. Coupling and cutoff quantifiers

The declared family uses one fixed positive K0. The same choice is used
for the lower signal, upper signal and any eventual tuning witness.
The running constant cannot be chosen independently for the two signs
or weakened with N. A separately handled finite prefix must retain the
same coupling data and cover the entire declared required regulator
set. It does not authorize a different mass-dependent weak-coupling
choice for each finite cutoff.

For the present family, K0 equals one and every three-divisible N at
least 36 is required. An eventual upper-side theorem must cover that
whole set, not only an unspecified tail or a finite list. The original
construction permits an allowed sufficiently large family; the
presently declared family is not reduced to evade a failed finite case.

The frozen criterion requires a prescribed physical output coupling
to be solved simultaneously if the chosen construction prescribes
one. It does not add an output-coupling condition to a construction
that uses the explicitly allowed bare logarithmic family. Therefore
the full C16 coupled-output theorem is not an extra prerequisite
invented for the isolated positive-side atom. Conversely, fixing a
bare parameter would not discharge an output constraint if such a
constraint were part of the chosen manifest.

## 5. Inherited coefficients and first completion of an existing atom

The exact leading coefficients are already inherited results. The
full numerator calibration, Git blob
`7045cdbdfecc4a2fb134032bbe202d44d89764ef`, equation (3), proves

\[
\deg_mP_N=12N^4-2t,
\qquad
[m^{12N^4-2t}]P_N
\ge\frac{288e^{-48\beta N^4}}
 {(10816\beta^2)^{2N/3}}>0.
\]

The determinant anchor, Git blob
`78763b28c179c38dea01e473f99fcab8df8c4a31`, equations (3)–(4), proves

\[
\deg_m\widehat\delta_N=12N^4-2t-1,
\qquad
[m^{12N^4-2t-1}]\widehat\delta_N
\ge\frac{3072e^{-48\beta N^4}}
 {(10816\beta^2)^{2N/3}}>0.
\]

These are actual complete physical coefficients for every admitted
beta, with the original independent integrations. Their strictness,
their full-spinor traces and the large-mass quotient limit already
appear in the frozen history. Reproving them is not a new coefficient
theorem. The original static notation has E negative and B positive;
using coherent norms equal to minus twice E and twice B reproduces
the same coefficients, rather than changing their physical signs.

The refinement's non-overlap audit, Git blob
`e2808be7c0df90a3b549a4cfe0e4f76f105cdcf2`, explicitly excludes a new
leaf for those already proved coefficients. No such leaf is proposed.
The current B08.3.4 is an existing, uncredited whole atom. Its first
completion by a separately reviewed construction using inherited
coefficients is not automatically a duplicate award for B08.2 or
B08.3.6. A new explicit bound controlling every remaining polynomial
coefficient, together with an actual common-family endpoint and its
strict normalized margin, must be assessed against the displayed
B08.3.4 result.

No frozen acceptance clause requires a novel core estimate as an
additional condition for first completion of an existing atom. The
reviewer therefore does not impose that stronger test. The distinction
is between reawarding an already credited result or changing the
rubric, and completing the existing full sign statement with an
explicit additional construction. All inherited ingredients must
remain attributed and receive no separate score increment.

If, and only if, the complete endpoint proof passes its distinct
mathematical and scope review and is published under the ledger's
evidence rules, the existing weight of B08.3.4 is

\[
\frac1{25},\qquad
\frac{1011}{25}+\frac1{25}
=\frac{1012}{25}=40.48.
\]

This arithmetic does not itself award that weight. B08.3.3, B08.3.5,
B08.4, B08.5 and original B08 remain open unless their separate full
statements are proved. The remaining three new current-form and
transfer-defect notes do not receive additional endpoint credit.
