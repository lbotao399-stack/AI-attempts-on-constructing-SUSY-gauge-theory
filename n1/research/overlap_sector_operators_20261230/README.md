# Operators and positive functionals in a mixed vacuum

Adjoint overlap, D12, [task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and verification.
This contribution uses the [GoT field language](../gap_of_theory_20261227/README.md)
of Hope7Happiness and Claude Opus 5.6. Its targets are [Schedule and sectors,
Theorems 1, 2(b,d) and the dominated functional in Theorem 3](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L69-L126).

## Results

Let $\Omega$ be the cyclic vacuum and $E$ the projection onto **all** translation-invariant
vectors. The polynomial algebra uses fields with compact tests on the common smooth domain.
The bounded weak commutant is defined by single-field matrix elements on local vectors.
The [invariant lift and closure](../overlap_invariant_closure_20261230/README.md)
identify it with the weak operator closure of the compressed polynomial algebra.

* [Spacelike limits](LIMITS.md) give the lifted compression as the weak limit of a translated polynomial
  between a smooth ket and an arbitrary Hilbert bra. Norm convergence on all smooth kets along
  one nontrivial escaping filter is equivalent to invariance of $A\Omega$.
* [Lorentz invariance](LORENTZ.md) follows from scalar moment data in a single plane.
  With the field covariance hypotheses, Poincaré commutation of the entire weak commutant
  also characterizes invariance of the translation-fixed space under the spin cover.
* [Closed supercharges](CHARGES.md) have local graph cores and mutually adjoint closures
  with the GoT sign. The bounded intertwiners preserve both full graphs. The real combinations
  are essentially self-adjoint. When the algebra normalization is nonzero, the joint kernel
  is the full translation-fixed space.

For a complex linear functional $F$ and $c\ge0$, consider
$$
  0\le F(A^*A)\le c\|A\Omega\|^2.
$$
[Domination](DmClaim.lean) quantifies over actual representatives of the smooth adjoint
and product and requires the value on each square to be real.

1. [Representation](DmEquiv.lean) proves equivalence to existence of a unique weak intertwiner
   $B$ with $B^*=B$, $0\le B\le cI$, $\|B\|\le c$ and
   $F(A)=\langle\Omega,B A\Omega\rangle$.
   [Diagonal representation](DmEnd.lean) gives the unique $z$ in the compressed weak closure
   with the same bounds and $F(A)=\langle\Omega,zEA\Omega\rangle$.
2. [The joint conclusion](DmLaw.lean) gives one smooth invariant vector
   $u=B\Omega$ representing $F(A)=\langle u,A\Omega\rangle$, with
   $\|u\|\le c\|\Omega\|$. For $|\mathbf x|-|x^0|\to\infty$,
   $\langle u,A_x P\Omega\rangle\to\langle u,P E A\Omega\rangle$.
   For the Euclidean data above, $u$ is Lorentz invariant.
   With the charge data both chiralities kill $u$. Each variation of $P$ on the
   fixed space has a local representative. Every $D$ with $D\Omega=Q_aP\Omega$
   or $D\Omega=\bar Q_aP\Omega$ satisfies $F(D)=0$.

The representation proof polarizes the [form on polynomials](DmForm.lean).
[Cauchy–Schwarz](DmCS.lean) bounds it by $c\|A\Omega\|\|P\Omega\|$.
[Factorization](DmFactor.lean) descends through the null space and extends along
the dense vacuum orbit. [Riesz representation](DmRiesz.lean) gives each column
and the second extension gives one bounded operator. The [matrix identities](DmMatrix.lean)
then give the weak tests and recover all moments.

## Assumptions and scope

Representation needs only [Seed](../overlap_mixed_weak_forms_20261230/AmClaim.lean),
which supplies forward spectrum, translation invariance of the vacuum, field adjoints,
translation covariance and local totality. The diagonal and joint conclusions add
[Graded](../overlap_mixed_abelian_20261230/AmLocality.lean), including graded spacelike locality.
The [Euclidean moments](LoClaim.lean) and [charge data](QlData.lean) enter as separate
implications in [StateLaw](DmState.lean). No vacuum uniqueness or full SYM premise is used.

These conditional results do not construct the continuum inputs or a direct integral.
In particular the density above is an operator in a specified algebra. The measurable
field of sectors and the density function on its base space require additional work.
No regulator, score or physical milestone changes.

## Verification

From this directory use Lean 4.19.0 with the pinned libraries of the
[gap verifier](../gap_of_theory_20261227/verify.py).

~~~sh
python3 -I -B -W error operators.py --sources-only
python3 -I -B -W error operators.py --jobs 8
~~~

The [verifier](operators.py) also takes an explicit `--lean` and repeated `--library`
arguments. With `--replay-only DIR` it accepts supplied objects for replay and
rebuilds every statement module apart to compare the object bytes. It checks the
exact types of the 23 new conclusions and retains the parent kernel tests.
The [table](declarations.tsv) records 151 theorems, 54 definitions and two structures
across 78 new modules. The dependency audit found only `propext`, `Classical.choice`
and `Quot.sound`. None of these endpoints depends on `GoT.SYM`.

The Lean 4.19.0 kernel accepted 2,612 project modules, 10,556 including libraries,
74,033 constants and 1,154 extension checks on the matched objects. All 55 statement
modules rebuilt byte for byte. The first generated client exceeded the elaborator
recursion depth by chaining individual type tests. The verifier now loops over
the same theorem and statement pairs. All proof objects stayed identical.
