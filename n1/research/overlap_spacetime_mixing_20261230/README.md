# Spacetime mixing and clustering of local field products

Task #305. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and verification.
The underlying theory is [GoT](../gap_of_theory_20261227/README.md) by Hope7Happiness and Claude Opus 5.6.

The two limits in [Sectors, Theorem 3(d), equation (5)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L110-L117)
concern different domains. [The first](MixEscape.lean) holds for arbitrary
Hilbert vectors. [The second](MixPolynomial.lean) evaluates an unbounded
operator between two vectors in the common smooth domain.

## Statements and scope

| Original assertion | Checked statement | Remaining input |
| --- | --- | --- |
| Theorem 3(c), invariant vectors, and the first limit in (5) | [criterion](MixClaim.lean) gives an equivalence. All matrix elements of translations converge to those of the vacuum projection whenever the Euclidean norm of the spacetime displacement tends to infinity. | A strongly continuous unitary Poincaré representation with normalized translation-invariant vacuum. One must establish the uniqueness of the invariant line or the mixing property. |
| Theorem 3(d), second limit in (5) | [spatial](MixEnd.lean) treats every compactly smeared field polynomial at equal time. [local_cluster](MixLocal.lean) allows any family with spatial length minus absolute time tending to infinity. | A theory satisfying [SYM](../gap_of_theory_20261227/GoT/Defs.lean#L424) in the chosen sector. |
| Same conclusions under reduced data | [reduced](MixReduced.lean) applies [the weak Ward reduction](../overlap_weak_charge_ward_20261230/README.md) in that sector. | The retained physical assumptions including vacuum uniqueness, ordinary norm totality and the two chiral families of local charge matrix limits. |

These are weak limits. No speed, uniformity over words or strong operator
convergence is asserted. The mixture can have extra invariant vectors.
This argument neither splits that mixture nor constructs its extremal
sectors from the lattice. It does not use a numerical gap bound or
introduce any change to the milestone map.

## Proof

1. Along a refining ultrafilter take a limit of the unit directions
   [on the sphere](MixDirection.lean). Use the bounded-operator cluster
   construction to obtain a [weak orbit limit](MixOrbit.lean) along the
   same ultrafilter. No countable dense subset of the Hilbert space is
   required.
2. Let the displacement be $X$, its limiting direction $x$, and let
   $t=s/(2\|X\|)$. The determinant-one matrix
   $\sqrt{1+t^2}I+t\sigma_j$ tends to the identity. Its
   [Lorentz action](MixAction.lean) displaces $X$ by a vector tending to
   $s(x_j e_0+x_0 e_j)$. [Moving the test vector](MixMove.lean) in the
   weak limit shows that this entire line fixes the limit.
3. [Repeat on a fixed line](MixFirst.lean). If $x_j$ is nonzero for a
   spatial index $j$, a second boost along a different spatial index
   $k$ gives $x_j e_k$. From one spatial axis obtain the time axis and
   then all the others. A purely temporal $x$ already yields the spatial
   axes. This [covers null directions as well](MixReach.lean). The
   unique invariant line determines the limit. Conversely a fixed vector
   has constant matrix elements, so the first limit forces it onto that
   line.
4. The [compact polynomial span](MixLocal.lean) contains the identity
   and is [closed under multiplication](MixProd.lean) and
   [formal adjoints on smooth vectors](MixAdj.lean). Split each fixed
   field into its two parity parts. The translated word passes an
   [odd insertion](MixAcross.lean) with parity applied to every moving
   label in its original order. The central Lorentz element fixes the
   vacuum, so [this change preserves the vacuum coefficient](MixParity.lean).
   The adjoint of the fixed insertion acts on the bra. This gives
   [induction on the ket word](MixFields.lean).
5. A [single energy norm](MixNorm.lean) controls each translated word
   uniformly in the displacement. Use one local sequence converging in
   all energy norms and [pass to the limit](MixPass.lean) on the smooth
   domain. This step only needs the energy order of the current word.

## Reproduction

Use Lean 4.19.0 and the Mathlib roots of the original gap verification.
From this directory run

```sh
python3 -I -B -W error mixing.py --sources-only
python3 -I -B -W error mixing.py --jobs 8
```

Use `--lean` to select the compiler and repeat `--library` for the
library roots. For a matching built closure use `--replay-only DIR`.
Both kernel modes rebuild 37 statement modules separately, compare the
objects byte for byte and check the exact types of the four results
and their inherited targets. The initial pair mentioned in the base
driver log is part of this larger set.

This layer adds 40 modules with 76 theorems and 22 definitions.
The replay checked 2,418 project modules (10,362 including libraries),
73,232 constants and 670 cumulative extension declarations. Only
`propext`, `Classical.choice` and `Quot.sound` occur as axioms.
A separate dependency check found no `GoT.SYM` under `criterion`.
The `local_cluster` statement takes the entire `SYM` structure. Its proof
uses the field and vacuum laws, including locality and cyclicity.
