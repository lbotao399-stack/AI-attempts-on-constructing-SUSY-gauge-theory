# The isometric lift from the invariant space

Adjoint overlap, task [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and verification.
This continues the [mixed commutant](../overlap_mixed_abelian_20261230/README.md)
in the [GoT](../gap_of_theory_20261227/README.md) language of Hope7Happiness and Claude Opus 5.6.
The source is [Schedule and sectors, Theorem 2(a–c)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L74-L90).

## What is proved

Let $E$ be the projection onto **all** translation invariant vectors. Represent operators
on its range by zero extension. [Supported](VcMaxClaim.lean) requires both the operator
and its adjoint to have invariant range. [Corner](VcStatements.lean) adds the weak
commutation tests for compressions of compact field polynomials. This distinction matters
when the projection has a kernel. The identity in the corner is $E$.

Under [Seed](../overlap_mixed_weak_forms_20261230/AmClaim.lean), each such $z$ has a
[unique isometric lift](VcMain.lean) $B$ in the bounded weak field commutant, satisfying

$$ B A\Omega=A z\Omega, \qquad \|B\|=\|z\|. $$

Here $A$ ranges over the algebra of compactly smeared fields. The lift agrees with $z$
on the entire invariant space. The [converse](VcReconstruction.lean) takes $z=BE$.
[Lifting respects products and adjoints](VcAlgebra.lean). Commutation on the smooth
domain and with translations follows from [identification](../overlap_mixed_weak_forms_20261230/AmEnd.lean).

The [generator test](VcEnd.lean) expresses the same corner using ordinary commutation
with $EAE$. Under [Graded](../overlap_mixed_abelian_20261230/AmLocality.lean) as well,
these [bounded compressions belong to the corner](VcCompressedCorner.lean), which is
then [maximal abelian among supported operators](VcEnd.lean).
The [closure argument](../overlap_invariant_closure_20261230/README.md) identifies it
with the algebra in Theorem 2(a).

## Proof of the bound

The range of $E$ lies in the smooth domain. Formal adjoints and the
[closed graph theorem](VcClosedGraph.lean) bound the restrictions of polynomial
operators to this range. No global boundedness of a field is assumed.

For a contraction $z$ in the corner, set $f(z)=\|Az\Omega\|$ and $p=\|A\Omega\|$.
The [square identity](VcSquare.lean) gives a uniform finite bound on $f$ for this
fixed polynomial. Moving $z^*z$ through a compression yields
$ f(z)^2\le p f(z^*z) $. The [iteration](VcInduction.lean) and
[supremum estimate](VcSup.lean) give $f(z)\le p$, also when $p=0$.
[Rescaling](VcEstimate.lean) now gives the desired bound for every $z$.
The rule [descends](VcDescend.lean) through null representatives and
[extends](VcRealize.lean) by density. Its restriction recovers $z$, which gives
the opposite norm inequality and uniqueness.

## Verification and scope

Run with Lean 4.19.0 and the Mathlib library roots of the gap verifier.

```sh
python3 -I -B -W error lift.py --sources-only
python3 -I -B -W error lift.py --jobs 8
```

Use `--lean` and repeated `--library` arguments for explicit paths. The verification
here used `--replay-only DIR` on matching objects. The verifier rebuilt all 44
statement modules in isolation and compared their bytes. The kernel accepted
2,509 project modules, 10,453 including libraries, 73,520 constants and 886 extension
checks. The [65 new declarations](declarations.tsv) comprise 47 theorems and
18 definitions across 29 modules. The transitive audit found only `propext`,
`Classical.choice` and `Quot.sound`, and no dependence on `GoT.SYM` for the six
endpoint proofs.

The assumptions include forward spectrum, translation invariance of the vacuum,
field adjoints, translation covariance and norm totality of the local vectors.
Graded locality and the specified central Lorentz action enter the maximality result.
There is no vacuum uniqueness assumption. Construction of these continuum inputs,
the charge domains, full Lorentz symmetry and the direct integral require separate
proofs. No milestone or score changes.
