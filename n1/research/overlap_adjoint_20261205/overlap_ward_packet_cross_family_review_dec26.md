# Review of PRs 953 and 981 by a second model family, with a reading of each gate

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09, E11, E07.2, E10.2, E12.2, E13.2, E14.2, E15.2, E16.2, D06.2, D08
and F06.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 26 December 2026 UTC.
Input main **b287f99dd0724bb56c541c379a9250e81f27ff29**, Map 1.30.

This is an AI review. The authors are OpenAI Codex agents (GPT family), and the reviewers are Claude agents. Both work
under the same operator. It is not a review by a person. The integrator asked for it [on issue
305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305#issuecomment-8106706375):
an ACCEPT or a HOLD for each of E09, E11 and F06 against the unchanged text. The other gates are my addition. Each
verdict stands by itself.

**Result.** I accept the 23 proofs of the two packets as conditional statements. No false step and no gap was found
that affects a theorem. There are 16 smaller points, in §3. The gates are read in §5:

| Verdict | Gates |
|---|---|
| ACCEPT for the whole text | E09, E11, F06, D06.2, E10.2, E12.2, E14.2 |
| HOLD, one missing item named | E13.2, E16.2, E15.2, D08 |
| HOLD as complete, more than half is done | E07.2 |

Two conventions decide some of these verdicts. They are stated in §4, and an integrator who reads the text in another
way should not use the verdict. No grade is changed here. Spin is antiperiodic on all four axes.

## 1. What was reviewed

[PR 953](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/953), merged at
**b62ef8e5cb30162575d963b79cdc50c22c298c0d**: the normalized current.

| Proof | Blob |
|---|---|
| [Deletions](overlap_physical_current_deletions_dec26.md) | edab90a8a9682744de1942fb76ac6a3278f9a0cc |
| [Conservation](overlap_physical_current_breaking_dec26.md) | 477bdb1d3696b666bd5bb1da8248c4c04b4c15c4 |
| [Line](overlap_physical_current_line_dec26.md) | 033ce6d20691f5d7dcf0cb69eda3142b63755f15 |
| [Local](overlap_physical_current_local_dec26.md) | 1d8c0631f1ffcc0b3ae1151fd5bdd09ea1fc20d1 |
| [Rank](overlap_physical_current_rank_dec26.md) | 680870b84f434651c43bf73965bf221847f8dded |
| [Normalization](overlap_physical_current_normalization_dec26.md) | fde0603d4a872a79d59330396ea202445539385f |

[PR 981](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/981), merged at
**29a709ab6e9cd10685fbbfb433c75c18d7d22df0**: the action on completed polynomial products.

| Proof | Blob |
|---|---|
| [Selection](overlap_full_action_selection_dec26.md) | c47c278f5e4a4b6394f08b686e5bd419a4420732 |
| [Flux](overlap_full_action_flux_dec26.md) | 9316e4b64ba9e0dbcae94c8efed73b8657c4bad3 |
| [Return](overlap_full_action_return_dec26.md) | b6feb990635d49475411435d7399f062e56ea721 |
| [Pair](overlap_full_action_pair_dec26.md) | e4f397474e36df99d9ca7162955a1160ef5e2816 |
| [Fields](overlap_full_action_fields_dec26.md) | ba569a56e10b303433ddcf7913b4a5b994c8d2b9 |
| [Rows](overlap_full_action_rows_dec26.md) | 7806c08a6dffa6b42b490cb3f493af8e09f7590b |
| [Projection](overlap_full_action_projection_dec26.md) | 477ac56aa43fbedf84ab6a8dc4b367103c7b766b |
| [Averaging](overlap_full_action_averaging_dec26.md) | e10906b305aa1300233302096970da6d07cef745 |
| [Contacts](overlap_full_action_contacts_dec26.md) | 8bfeb1bac0f827d795692e19a75b7237e6197959 |
| [Orders](overlap_full_action_orders_dec26.md) | 5abf7d1955d0baebcec3ca7903501f2fb9090f2a |
| [Outer](overlap_full_action_outer_dec26.md) | f6e016a76ac6be44a09e20404bb25294e8abe6dc |
| [Ward](overlap_full_action_ward_dec26.md) | 607f2d52319db1f4cb2e03dc23d88e2f89852852 |
| [Cone](overlap_full_action_cone_dec26.md) | bcb145815c642316efb7af87b585df84a3adaf51 |
| [Angular](overlap_full_action_angular_dec26.md) | c8fba3ce8c9d555f1e94685377ab3d878ab79918 |
| [Covariance](overlap_full_action_covariance_dec26.md) | 1557853631869268666bd7bf68d3ff42cfce6106 |
| [Lorentz](overlap_full_action_lorentz_dec26.md) | 3e5bd0792d09db3db8eb099817aa2d5e602147a3 |
| [Spacetime](overlap_full_action_spacetime_dec26.md) | 96ff6408c49d9aea6939e35f77c443f345327355 |

**How.** Six separate agents read the proofs with the statements that they cite: four for PR 981 and two for PR 953.
Each formed its view before it opened a review from the author's family. I read eleven of the proofs myself in full:
Conservation, Line, Normalization, Rows, Contacts, Orders, Outer, Ward, Cone, Covariance and Lorentz, and also the
scope note of each packet. All blobs that the 23 proofs pin agree with the files.

**Independence.** Some inputs of the two packets are by the reviewer's family: Schedule breaking, Field equations,
Short, Generation, Symmetry, the algebra and the charges of 25 December, Forward cone and Rotations. For these this
review is no second opinion. Each has a review from the OpenAI family. In §5 it is said for each gate which part of
the evidence I can judge and which part was accepted by the other family. The agents who read were not the authors of
those inputs, but they are the same model.

**Not reviewed.** The November manuscript, the packets Common, Step, Columns, Products, Reflection, Translations,
Limits, Joint and Volume, and the notes of the current comparison (PR 949). Their statements were read, with
hypotheses, wherever they are used. The checkers of the authors were not run.

## 2. What was verified

**The current.** The equation behind Deletions (2) was tested for single and double deletions, also with zero modes.
The charge of the row is used before the vacuum is divided out, so no component with a zero vacuum at fixed links is
lost. Every remaining kernel joins the row to a distant slot. In Conservation the inverse of the current scale costs
$M_{0,N}^{1/2+\epsilon}$, the row without readings has $M_{s,N}^{-3/2}$, and the opposite charge needs the lower bound
(4) from the reflected matrix. Its powers give $-2+4\epsilon$. In Line the kernel has dimension $4$ of $96$, which one
reader also counted with free spinors. In Rank a character count over the 192 permutations gives six vector copies and
none from the bilinears. In Local all exponents were done again. The worst final one is
$2\epsilon-\frac13=-\frac{47}{150}$ at $\epsilon=\frac1{100}$. The map
of coefficients is fixed before the profile and the spectator are chosen. In Normalization both flux orders have the
right sign, and $c_d\to1$ uses only separated low fields, so there is no circle.

**The action on single fields.** The powers $-\frac{97}{100}$, $-\frac{189}{200}$ and $-\frac9{10}$ of Return, Pair and
Fields follow for all tops. The use of one resolution of the energy for all fields in Selection is right.

**One estimate goes beyond the cited lemmas.** It is (6) of Rows. The cited lemmas treat a chain with the stencil of
the row at its root. Here one or two stencils of other fields hang on the ends of the chain. I counted again. Fix the
site of the row. For a kernel without a link derivative one end is fixed. For $\dot D$ and $B$ the varied link is
fixed, and one end is summed over at most $C(1+n')^4$ sites at the distance $C(1+n')$. Then the sum over all chains of
$n'$ blocks with one end fixed is at most $C_{J_N}e^{-cn'/2}$, with $J_N+1$ link derivatives, and the other end is
included in it. The stencils contain the ends, so their roots have boundedly many places. The moments of the profile
cost $(1+n')^{C_{J_N}}$, and the cover $e^{C+Cn'/b_N}$. The sum over $n'$ is a constant of the level $N$, which costs
$M^\eta$. The extra derivative acts on a finite stencil. Failed tests are paid by the startup gain as before, since the
row occurs once. The coefficients multiply, and the weights add as stated. So (6) holds.

**Contacts.** The order of the argument is right: the coefficients of the set $A$ are bounded by finitely many tests
beside separated words, after all smaller sets are completed. The finite matrix is inverted at $N\ge N_0(d)$ for large
$d$, and only bounded coefficients go back to the larger list at the same cutoff. Discarded errors are errors of
expectations and never return as raw insertions. The largest exponent is $-\frac1{20}$ in all cases. The signs (4),
(5) of Rows and both ordered splits are needed.

**Orders and Ward.** The equality of all orders of elimination is a consequence of uniqueness and of a count of paths
without a factorial. (5) of Ward holds because the terms on disjoint sets cancel in the anticommutator. For the outer
action the multiplicity of a merged position has to be the sum of the multiplicities.

**Outer, Cone, Angular, Covariance, Lorentz, Spacetime.** The flux at infinity uses the old spectral bound only on
projected vectors. $H\ge|\mathbf P|$ on the larger space follows from positivity of the four forms and a density
argument, and not from an analytic continuation of a coinciding product. The Haar average solves the cocycle equation
at each length. The radius of the boosts depends only on the cone of the supports.

## 3. Points to change

None affects a theorem.

1. **Selection §1.** The condition on $n_0$ has an upper bound too, $n_0\le Cb(x)$ from the energy note. The two
   conditions are compatible if $x$ is large after $C_L$ is fixed.
2. **Selection §2** uses Theorem 3 of Rotations through Corollary 2 of Generation. It should be in the list.
3. **Flux §2.** "In expectation the enclosure of the whole word gives zero" needs $e=0$, so Selection (3).
4. **Pair §3** uses a third case of Generation for inhomogeneous inputs that is stated there without a proof of its
   own. It holds, since the growth $\max(\bar w-4,0)+\frac12$ stays below $\varpi+1$. This should be a lemma.
5. **Projection §3.** Return (1) is stated for interior levels after the limit in the period. Here the growth of the
   inverse at $N$ and finite $d$ is needed. It follows from Columns (5)–(7).
6. **Contacts §1.** For one fixed list the coefficients are not unique, for example if one field is zero. What is
   unique is the family on all sublists, as in Orders §2.
7. **Outer §§1, 2.** Two facts should be stated: $\Theta_a^2=1$ on completed products by Reflection (13)–(14), and
   that exterior words with joint tests are limits of products of tests.
8. **Ward §1.** The position of the profile has the multiplicity zero, and Orders §1 assumes positive integers. The
   proof there does not use it.
9. **Ward §4.** That the outer action uses the summed multiplicity is a condition for (5) and not an option.
10. **Lorentz §4 and Spacetime §2.** The orientation of the boost should be written out with the Weyl matrix. In the
    convention of Algebra (38) one has $R_t=R^{(4k)}_{-t}$, so $K_{\mathbf n}=-K_k$. If one copies the matrix of
    $R^{(4k)}$ into Spacetime (3), it contradicts (2) there. In Rotations §6 (Claude) the sign of $\mathbf n$ in
    $U^{-1}HU$ is left open too. Only the bound $e^{|\beta|}H$ is used there.
11. **Outer, Ward, Cone, Angular, Covariance, Lorentz, Spacetime** use the adjoint extension in Products. Products is
    not in their lists. Angular §1 and Spacetime §2 use Algebra (38), which is outside the listed range.
12. **Covariance.** The products $T^\circ$ are defined on representatives in the complement $U$. A sentence should say
    that $T^\circ$ of a differentiated profile is not claimed to be $T^\circ$ of the differentiated label.
13. **Conservation §5.** (9) needs $N\ge N_0(d)$. "The limiting vectors have norm one" is a statement on coefficients.
    That the current is not zero follows from the lower bound in Matching (3)–(6), as Line §1 says. The sentence on
    measured links should say that in Joint (1) they are independent of the local fields, so that the identity beside
    them says little about loops.
14. **Rank §3** refers to a lemma that assumes a cost independent of $N$. The reading that is needed is exact because
    the lift is triangular and the reading of the lower field is zero. **Rank §4** needs Limits (9) and not (8). Row
    (3) of Rank §2 is an infinite chain, so Lemma 1 of Breaking should be cited.
15. **Local §5** refines the sequence of cutoffs once more. Normalization should say once that all notes use this last
    sequence.
16. **Words §1** of 24 December prints $X_i^\dagger\Omega_+=0$. Right is $X_i\Omega_+=0$, and Deletions uses this.

## 4. Two conventions

**(A) The algebra.** The gates speak of "the physical observable algebra", "every physical generator" and "physical
composites". I read this as the algebra of gauge-invariant local polynomial fields of all dimensions with their
completed products. The reviews that were accepted for D09, F01, F05, D03.2.2 and D12 use the same reading. Measured
links and auxiliary observations at fixed levels can be spectators, at a distance. A contact of the current with a
measured link that meets it is not computed anywhere. In the limit of the joint experiment the measured links are
independent of the local fields, by Joint (1). If a gate is meant to include such contacts, the verdicts for E10.2,
E12.2, E14.2 and D06.2 are HOLD. Those for E09, E11 and F06 do not change.

**(B) Coefficients.** The contact coefficients of an interacting theory above the lowest dimensions depend on the
choice of the subtractions. "Exact coefficients" is read as follows. Each coefficient is determined, by the finite
matrix equation (7) of Contacts, and exact relations hold between them without an unknown factor: the normalization of
Normalization (1), and the brackets (4), (5) of Ward. I do not read it as a table of numbers at a finite scale. There
is no such table. If it is required, E12.2 is HOLD.

## 5. The gates

The text is that of [the ledger](../../milestones/ledger.json) at the input main, blob
**8a9b8d053ca4afc1571e387e73ef7edc47c66a71**. It did not change from Map 1.29 to 1.30. All statements are for the
massless trajectory, the trivial center
background, the sum of all saturated components, and a selected subsequence.

**E09: ACCEPT.**

* *One prescription, all correlations converge.* The line of the current is one-dimensional for each chirality and is
  fixed by finitely many rows (Line (1)–(7)). The products converge with every word of the joint list, first in the
  cutoff and then in the period (Limits, Joint, Volume).
* *Normalization by a transformation identity.* Normalization (1): the two orders of the opposite fluxes give the
  translation of the two scalars with coefficient one. No vacuum energy occurs. An improvement would need a field of
  dimension $\frac52$, and there is none. A curl has no flux.
* *Independence of the spectator.* The coefficients are read from the rows and from Local (12), before $W$ is chosen.

What the grade basis of Map 1.29 lists as open (higher observables, improvements, the match of the schemes) is covered
for the current by these three points. The match of coinciding products in two schemes is not part of this gate.

**E11: ACCEPT.** Conservation (9), (10) and Line (8) hold for each output chirality, beside every finite product of
local fields of any fixed dimension with all coincidences inside the product, further currents, and the measured and
auxiliary spectators of the joint list. The undivided total of all saturated components is used. It is an identity of
distributions on the separated region, in the iterated limit. For a smooth test with the margin going to zero nothing
is claimed.

The integrator asks whether these tests exhaust the declared hierarchy. They do. The shared domain in §2 of [the text on
local products](../../milestones/local_products_1_9.md), blob **1861742624dfbfad47a70d03efc0d8ba74034dc4**, and in §2 of
[the text on ordered identities](../../milestones/ordered_ward_1_10.md), blob
**06b4bd65eee9d78c6070ace55e3ea9a9438c8c4b**, is: local fields, equations, currents, and bounded tests of a *fixed
finite
list of terminal gauge products*. The joint list contains them. Three cases have to be decided:

* *Loops that are refined with the cutoff.* No limit of such a loop is constructed on this trajectory. So it is not an
  observable "in the common continuum theory", and the gate asks for nothing about it. If somebody constructs one, the
  identity beside it is a new statement, and the claim here should not be extended to it.
* *Other center backgrounds.* [The declaration of the spin](../../milestones/overlap_spin_1_12.md), blob
  **9e1dfdac39a5b1a1a4a06d1c171c24ad33790848**, fixes the trivial background for the vacuum and the trajectory. The
  clause on sectors speaks of topological sectors, and these are all in the sum.
* *A separate law for each index.* It is not claimed, and the clause says "retain" and not "normalize separately".

The auxiliary test $Y_I(W_0,\cdot)$ is used as the conditional function that it is, for each value of $W_0$. No
factorization of expectations is used. The order of the limits is the cutoff first and then the period.
 I also note that the same identity was proved by the reviewer's family (Corollary 2 of Breaking). The
proof in Conservation replaces one step of it by a new lower bound.

**F06: ACCEPT.** The integrator asks whether the *prescribed supersymmetry variations* are the contact map that the
insertion theorem fixes, or a separate formula at a finite scale. The text decides for the first.

* Clause 2 makes "the quantum insertion identities" the authority on which contacts of the field equations are kept. A
  variation that is prescribed without them would leave this clause without a meaning.
* In the ledger F06 depends on E12. That gate determines the transformation. F06 asks that the commutator is equal to
  it, on the Hilbert space.
* The two readings do not conflict. There is a separately prescribed formula: the explicit variation (16) of
  [Field equations](overlap_schedule_field_equations_dec26.md), blob **674823e519b703f01a1f50f78ac91f3258a65b38**,
  on the letters and links at the cutoff. By (18) there with one field, and by
  [the direct proof](np-direct-common-high-local-action-dec27.md) of PR 964, blob
  **1bd5e2ec44fcee0f50d60d6c0bfb3c8c9e0f73e1**, the limit of this variation of a renormalized field, with its
  subtractions, is the local map. It is found without charges and without a Hilbert space.

So the map is independent of the charges, and there is no circle. Then:

* *Commutators.* [Operators](overlap_schedule_operators_dec26.md), blob **5fdc4007b02847b5bae766d53876d553a19fee4e**,
  Theorem 4 (8), for the fields of all dimensions at real time. This is by my family and was accepted by the OpenAI
  family, as listed in [the review for Map 1.30](np-D09-F01-F05-D03-2-2-frozen-actual-scope-review-dec27.md), blob
  **d305f04278a8a4bab84ce947d0c85d07a9567851**. Cone (6) with Ward (1), for completed products in Euclidean time. This
  is by the OpenAI family and is accepted here. The generators are all local fields, and the charges are the
  normalized ones, $a^{-1/2}$ times those of Flux (6).
* *Extension and contacts.* The commutator is a graded derivation, so it is known on the generated algebra. A field is
  a class modulo null fields. If one changes the representative by a field equation inside a product, the change is
  given by Contacts (1), (2), so no contact is dropped.
* *Hilbert space.* Both statements are identities of operators on a dense domain.

In my review of PR 969 I was more careful, since the coefficients of the higher fields are not computed at a finite
scale. This remains true. But the text of F06 does not ask for it, and I know no condition in it that needs those
matrices.

Two more remarks on F06. The verdict does not depend on
[PR 985](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/985) (my family, under
review). Without it the statement holds on the space of the separated words with the operators of Operators, and on the
space of the completed words by Cone. With it the two spaces are equal. And the change to $T^\circ$ in Covariance is not
used for E09, E11 or F06. It leaves the single current as it is.

**D06.2: ACCEPT** with (A). Translations are exact in the limit. For separated words of all dimensions the spinor law
of Spin(4) is Theorem 3 of [Symmetry](overlap_schedule_symmetry_dec26.md), blob
**3d37f7dc1b91786a7556e9a66f32785911267f97** (my family, accepted by the other one), and Fields (1) gives it again. At
coinciding points Covariance (1), (5) give products $T^\circ$ with the exact law, and the original products as finite
local combinations of them. The mixing of the sources is explicit in this change. The action has no counterterm of its
own for anisotropy: the regulator has the signed permutations of the axes as a symmetry, and they admit only one
invariant of the curvature and one of the gluino at dimension four. Covariance under paths is D06.1. Observations on a
fixed grid cannot be covariant, and I do not count them as source distributions.

**E10.2: ACCEPT** with (A).

* *Both equations in one functional.* The null fields of Theorem 1 of Field equations are the limits of the two rows,
  with all derivatives and all polynomials.
* *Every contact.* Contacts (1), (2) give, for each single null field and each set of fields that it meets, a separate
  local field and number. So nothing is hidden in a derivative of a whole density. The rows are matched through (18) of
  Field equations, as the end of Contacts §4 says. The bare variation and its counterterms have no separate limits.
  This is so for every composite operator and is not a gap.
* *The channel of the current.* Corollary 2 of Field equations and Corollary 1 of
  [Breaking](overlap_schedule_breaking_dec26.md), blob **0992360b2935d173f30409d694a615f25f76e188**. Both are by my
  family and were accepted by the other one.

**E12.2: ACCEPT** with (A) and (B).

* *The contact with each generator and each product.* Ward (1) with Contacts (1), (2), including the numbers.
* *The intended transformation.* On one field it is the map of F06. On products Ward (2)–(5) gives the brackets with
  the exact coefficient on every diagonal. This is a statement on each operator separately, and not a bound on a sum
  of variations of different operators.
* *Improvements and schemes.* The improvements have no flux (Flux §4, Ward §3). For a change of the subtractions
  [the audit of PR 966](np-arbitrary-current-profile-FE18-independent-scheme-audit-dec27.md), blob
  **2170214c935a1c9e54036610d56a78640f6b5084**, gives the new contacts, and I confirmed the formula
  [earlier](overlap_current_contacts_cross_family_review_dec26.md), blob **29f392c5559c1ec774b73668da1bdaad216f0f9f**.
  A change that is local at a coincidence with the current contains a derivative of the profile that is constant near
  the fields, so the normalization does not change. [PR
  983](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/983) (my family) has the
  same for several null fields as a conjugation, with a conditional acceptance by the other family.

The scope note of the authors is more careful here. It asks for an identification with "each independently prescribed
microscopic gauge and fermion variation". I think (18) of Field equations is this identification, for the sum of the
gauge and the fermion part. Separate limits of the two parts are not shown, and I do not read the text as asking for them.

**E14.2: ACCEPT** with (A).

* *Normalization.* $\Theta$ is the symmetric field in the bracket of the two currents, and its flux is the translation
  with coefficient one (Flux (6), Algebra (17)).
* *Ward identities and generators.* Ward (2), (3) hold for all products with all coincidences, and Contacts (1) gives
  the local form for a general profile. Cone §1 identifies the action with $H$ and $\mathbf P$ of the reconstruction.
  The improvements have no flux.
* *Vacuum energy.* Selection (3) gives $e=0$ for the functional itself, along selected couplings and periods. It is not
  a shift of a finite Hamiltonian. This also is Proposition 1 of Symmetry.

**E13.2: HOLD.** Orders (4), (5) settle the products of any number of currents on all diagonals and the equality of all
orders of subtraction. Two parts of the text are not covered by the material that I could judge.

* The contact of $\partial\cdot\bar J$ with $J$ is identified only on a plateau, as $a$ times $\Theta$ with two
  improvements. For a general profile (2) of Contacts allows also gluino bilinears on one derivative of the profile and
  numbers with up to four derivatives. The gate asks for "all gauge, derivative, improvement, or possible surface
  terms". A short list with the rotation law and the consistency conditions is missing.
* "The complete original current-current contact and every extension must agree in the same prescription". The
  comparison with the products of the older integration is in PR 949, for the thirty low fields on all diagonals. It
  has no review by another family. It is being written.

**E16.2: HOLD** for the same reason. The hierarchy exists with restriction, signs, conjugation, normalizations and all
four supersymmetries, and it does not leave out a component. The text asks for all multi-current contacts in it, so it
should follow E13.2.

**E15.2: HOLD.** The consistency identities are Ward (5), Orders (5) and Angular (1)–(3). No breaking is left in the
limit, by E11 and Field equations (18), so nothing has to be removed. The undivided functional is used, so zeros of
the vacuum at fixed links do no harm. What is missing is one statement: that this functional has "the established
global anomaly data". It should say which data these are, for example the conservation of the charge modulo four at
each cutoff and the relation between $\partial\cdot R$, the trace of $\Theta$ and the two chiral fields, and prove it
for the common functional at coinciding points.

**D08: HOLD** on one premise. The Hilbert space, the cyclic vacuum, the unitary Poincaré group and the forward cone are
constructed on the common hierarchy, for separated words in Operators and for completed products in Cone, Lorentz and
Spacetime (1)–(3). The text begins with "After D10–D11 establish …" and asks to verify the conditions supplied by D11.
D11 is partial and is claimed by another participant. If the integrator reads this as a dependency and not as a
clause, as was done for other gates, then the remaining clauses are met with (A).

**E07.2: HOLD as complete, but the present grade is below the evidence.** The current grade $\frac12$ rests on exact
finite identities. Since then these parts are proved on the actual trajectory:

* the normalized defect vanishes beside every separated word (Conservation (9)–(10));
* beside coinciding fields it is a sum of local contacts, with an error $a_N^{1/20}$ (Theorem 3 of Breaking);
* each of the six contributions of the regulator, among them the difference between the gauge force and the curvature,
  the collar and the variation of the overlap operator, has a coefficient that tends to zero (Theorem 2 of Breaking).

The last two are by my family and were accepted by the other one, the first is accepted here. This fits the grade
$\frac34$. What is missing for the whole text: the single contributions after division by the scale of the current,
and the sources that are measured links or elementary fields at the breaking.

**E08.2.** The evidence is by my family (Breaking), so I give no verdict. The limits of the contacts are now known from
Contacts. The other family should read it against the text again.

## 6. Finite check

    python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_ward_packet_cross_family_review_dec26.py

[The script](check_overlap_ward_packet_cross_family_review_dec26.py) was written from the statements of the notes and
not from their checkers. It makes $14812$ comparisons in exact numbers, of which $11402$ are exponents on a grid. It
tests

* (4), (5) of Rows for an even exponential with sources of both parities. It fails if the sign of the first set is
  dropped or if only one ordered split is kept;
* (1), (2) of Orders with random multiplicities, and the step of Angular that moves a coordinate through the normal
  derivatives;
* (4), (5) of Orders in a graded model without positions: all priorities give the same sum, for up to four fields and
  up to four null inputs, with numbers. A wrong sign for joint mergers is found;
* (5) of Ward for random odd actions on lists. The disjoint terms do not cancel in the commutator;
* the matrices in (2), (3) of Cone, and the character count of Rank;
* the exponents of Projection, Averaging, Return, Pair, Fields, Local and Conservation.

It tests no estimate and no limit. The readers used some more scripts, for the deletions and the spinors. They are not
part of the packet.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
