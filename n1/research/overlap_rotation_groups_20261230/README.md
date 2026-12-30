# Euclidean rotations and one-parameter boosts on the reflection space

Adjoint overlap, D08 and D12, [task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), Lean proofs and verification.
The underlying [GoT definitions](../gap_of_theory_20261227/GoT/Defs.lean) are by Hope7Happiness and Claude Opus 5.6.

[Rotations on compact products, §§1–4](../overlap_adjoint_20261205/overlap_full_action_lorentz_dec26.md#L34-L320)
asks for a common cone domain, continuation with a radius independent of the
word, and a unitary group law. This package proves the one-angle continuation
from scalar Gram data, constructs the spatial spin action from word identities,
and proves the global extension theorem for a local product law on $SL(2,ℂ)$.

## What the constructions give

[RotationFamily.common](RchEnd.lean) proves [JointClaim](RchClaim.lean).
It starts with the same ordered positive-word data as the
[common reconstruction](../overlap_euclidean_energy_20261230/README.md)
and a [spatial spin action on finite word sums](OsSpinClaim.lean).
The nonzero reflection space, unit vacuum, slab insertion core, heat, four
translations and spatial spin representation all live on one space.

* Spatial rotations preserve the heat, transform translations and preserve
  every cone domain. A full turn acts by the word parity. Finite-orbit
  vectors are dense. Density **inside** a cone uses the extra
  [IntegralLabels](OsFiniteClaim.lean) condition that Haar-smearing the
  scalar coefficients against a finite-shift test has a finite word
  representative there.
* For every [family of small turns](TurClaim.lean) on words in one cone,
  the scalar balance law, diagonal continuity, identity and empty-word
  tests give a unique strongly continuous unitary group. Each cone vector
  has a holomorphic continuation on the strip $|\operatorname{Re}z|<r/32$,
  where $r$ is the supplied angular radius. The width is uniform in the
  vector. Evolution along the negative imaginary axis acts by these
  unitaries. The group fixes the empty word and has a unique symmetric
  generator on its smooth-orbit domain. See the [continuation proof](STRIP.md).
* Independently, [OsReflection.lorentz_extension](OsGlobalEnd.lean)
  promotes a local law and strong continuity at one to a unique strongly
  continuous global action. Lean proves simple connectedness and local
  path connectedness of the actual determinant-one matrix group used by
  GoT. [LocalProduct](OsGlobalClaim.lean) is one law on a common neighborhood,
  with no topology required on the target group for the algebraic extension.

## What remains open

The separate one-angle laws alone give no compatibility between distinct
directions. It remains to produce the common multi-angle germ, verify its
product law and show that it intertwines all translations. The global
extension theorem is conditional on this germ. In particular the
[Cover](../overlap_euclidean_energy_20261230/CteData.lean) in the common
reconstruction remains an input. The statements also retain the physical
cutoff and volume hypotheses, word actions and coefficient tests. They
give no end-to-end construction, unconditional mass gap, or score change.
The regulator and mass range are unchanged.

## Reproduction

Use Lean 4.19.0 with the pinned libraries of the
[gap verifier](../gap_of_theory_20261227/verify.py). From this directory run

~~~sh
python3 -I -B -W error rotations.py --sources-only
python3 -I -B -W error rotations.py --jobs 8
~~~

The [verifier](rotations.py) also accepts `--lean`, repeated `--library`
and `--replay-only DIR` with supplied objects. The
[declaration table](declarations.tsv) covers 90 new modules with
186 theorems, 66 definitions and 12 structures. The 24 new endpoint
theorems have no dependency on `GoT.SYM`. Their transitive axiom set is
`propext`, `Classical.choice` and `Quot.sound`.

A trust-zero kernel replay with matched objects accepted 3,265 project
modules, 80,890 constants and 2,985 extension checks. The 169 statement
and support modules compiled separately to identical object bytes.
The generated client had SHA256
`fdfd3e36455a5631d60d44f0c93d3464f1f0bd3e4806ea1e6878df80bffd4e70`.
