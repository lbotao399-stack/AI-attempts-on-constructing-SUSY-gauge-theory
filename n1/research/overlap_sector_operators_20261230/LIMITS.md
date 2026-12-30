# The spatial limit of a local polynomial in a mixed vacuum

Task #305. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and verification.
The ambient field language is [GoT](../gap_of_theory_20261227/README.md) by Hope7Happiness and Claude Opus 5.6.

[Schedule and sectors, Theorem 2(d), equation (3)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L90-L93)
and its [proof](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L287-L308) are the target.
The source blob at input `8f2da8a87e6e7abdb20ae21726e281299b7b9b3a` is
`6796a9758621aeedf3eb7ae0f3dc992f681d19de`.

Let $E$ project onto all translation-invariant vectors. For a polynomial $A$ in
compactly smeared fields let $Z_A$ be the [unique isometric lift](../overlap_invariant_lift_20261230/VcStatements.lean)
of $EAE$. The results use [Seed](../overlap_mixed_weak_forms_20261230/AmClaim.lean) and
[Graded](../overlap_mixed_abelian_20261230/AmLocality.lean), allowing several invariant vectors.
They assume forward spectrum, a translation-invariant cyclic vacuum, field adjoints
and translation covariance, action of the grading element and spacelike graded
locality. The arguments require no field energy bound or vacuum uniqueness.

* [SectorLimit.spatial](SzLocal.lean) proves (3) for every $A,B,B'$ in the local
  polynomial algebra. [SectorLimit.spacelike](SzSpacelike.lean) gives
  $\langle w,A_x v\rangle\to\langle w,Z_A v\rangle$ for every smooth $v$ and
  every Hilbert vector $w$ whenever $|\mathbf x|-|x^0|\to\infty$.
* [SectorLimit.detect](SzDetect.lean) identifies an arbitrary bounded candidate
  with $Z_A$ iff it gives all the limits between local vectors along even **one**
  such nontrivial filter. This uses totality on both sides.
* [SectorLimit.variance](SzVariance.lean) proves
  $\|A_x v-Z_Av\|^2\to\operatorname{Re}\langle v,Z_{A^*A}v\rangle-\|Z_Av\|^2$.
  Here $A^*$ denotes an adjoint on the common smooth domain.
  [SectorLimit.strong_criterion](SzEnd.lean) shows that norm convergence on
  every smooth ket holds iff $A\Omega$ is translation invariant. This criterion
  concerns the vectors on that domain. The translated fields can be unbounded.

[Parity](SzTwist.lean) leaves the projected vacuum word unchanged, so the two
graded exchanges in the [word induction](SzWords.lean) have the same projected
input. [Linearity](SzSpan.lean) and [lifting](SzLift.lean) give the desired local
matrix elements. The separate [orbit bound](SzBound.lean) needs only an adjoint
on the smooth domain. For each smooth $v$, the map $C\mapsto ACv$ on the Banach
space of bounded operators commuting with translations has a [closed graph](SzGraph.lean).
Its graph is cut out by the adjoint identities and membership of the output in
the closure of the smooth space. Taking $C=U(-x)$ gives a uniform bound in $x$.
Apply the bound to $A^*$ and then to $A$ to [extend both tests](SzExtend.lean).
Finally, [zero variance](SzFixed.lean) follows by testing the lifted second
moment and $Z_A^* Z_A$ on the separating vacuum when $A\Omega$ is invariant.

The 19 modules contain [45 named declarations](declarations.tsv), 33 theorems
and 12 definitions. Each was checked with Lean 4.19.0, `--trust=0`, and
`#print axioms`. Every report used only propext, Classical.choice and Quot.sound.
The two statement modules are [SzClaim](SzClaim.lean) and [SzStrongClaim](SzStrongClaim.lean).
This is a conditional continuum result. It supplies neither the direct integral
nor the physical construction and changes no assessment.
