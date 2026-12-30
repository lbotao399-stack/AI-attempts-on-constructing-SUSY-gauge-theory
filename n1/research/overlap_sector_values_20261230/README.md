# Vacuum purity and chiral moments

Adjoint overlap, D12, [task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and verification.
The [GoT field language](../gap_of_theory_20261227/README.md) is by Hope7Happiness
and Claude Opus 5.6. The source is [Schedule and sectors, Theorems 3 and 4](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L95-L152).
This extends the [mixed-vacuum operator results](../overlap_sector_operators_20261230/README.md).

## Testing purity inside one representation

Write $\omega(A)=\langle\Omega,A\Omega\rangle$ for the state on compactly smeared
local polynomials. The [definitions](PuClaim.lean) use positivity on each $A^*A$
with the adjoint specified by its matrix elements on the common smooth domain.
The [purity theorem](PuEnd.lean) proves the following equivalences for a unit vacuum.

1. The state is extreme among all normalized positive functionals on these polynomials.
2. Every positive $F$ dominated by $c\omega$ on squares is $r\omega$ for some $0\le r\le c$.
3. Every bounded operator passing the single-field weak commutation tests is scalar.
4. The translation-invariant subspace is the vacuum line.
5. Translations mix to the vacuum projection at spacelike infinity.
6. Each polynomial translated to spacelike infinity converges in matrix elements
   to its vacuum mean times the identity, for every smooth ket and every Hilbert bra.

The first equivalence uses only normalization. To handle $F(1)=0$, the
[convex decomposition](PuReverse.lean) adds $\omega$ to both $F$ and
$c\omega-F$ before normalization. The [converse](PuBlend.lean) tests one summand
of a convex decomposition on every square. Under [Seed](../overlap_mixed_weak_forms_20261230/AmClaim.lean)
the first three conditions are equivalent. This uses the [dominated functional
theorem](../overlap_sector_operators_20261230/DmLaw.lean) and
[polarization](PuPolar.lean) of the squares of $B,B+1,B+i1$. The implication
from 4 to 3 also holds at this stage. Adding [Graded](../overlap_mixed_abelian_20261230/AmLocality.lean)
gives the full chain. In the reverse direction it suffices to [test one spatial
ray](PuEscape.lean) and use cyclicity.

## Field values and moments

* [Invariant values](VALUES.md) construct the linear map $V\mapsto z_V$ and
  establish its bounds, symmetries and vanishing rules under explicit field laws.
* [Chiral moments](CHIRAL.md) treat the mixed representation. They construct
  the spectral operators and prove the ordered Euclidean formula, with existence
  and uniqueness of the reconstructed values off the collision set. The passage
  to scalar kernels here takes diagonal coordinates and indicator tests as inputs.
* [Local complex rotations](GERMS.md), [real derivatives](DERIVATIVES.md) and
  [reflection](REFLECTION.md) give criteria for the Lorentz conclusion in a
  mixed vacuum. [PureMoments.reflected](PvEnd.lean) applies the reflection
  criterion to the unique smooth vector representing each dominated positive
  functional. It is fixed under translations and the spin cover, is killed by
  both charge families and represents a functional satisfying the Ward identities.

For an extreme state, [PureMoments.factor](PvEnd.lean) constructs one complex-linear
$\eta$ on the original field labels. Its value on $V$ gives the vacuum expectation
of $\varphi_V(h)$ divided by the integral of the test when that integral is nonzero.
The identity before division holds for every Schwartz test. Both charge variations
have value zero. For every finite family of chiral labels the reconstructed
function between any translation-invariant bra $w$ and smooth translation-invariant ket $v$ exists and obeys
$$
 F(x)=\left(\prod_i\eta(V_i)\right)\langle w,v\rangle
 \qquad (x_i\ne x_j\text{ for }i\ne j).
$$

The [precise hypotheses](PvClaim.lean) for the product formula include Seed,
Graded, unit norm, extremality, the charge data with nonzero normalization,
a polynomial energy bound and the spin sign. The reflection result has its own
Euclidean input and allows mixtures. These are conditional continuum results.
Existence of the physical hierarchy, the full direct integral and any mass gap
remain separate questions. No assessment changes.

## Verification

Run in this directory with Lean 4.19.0 and the pinned libraries of the
[gap verifier](../gap_of_theory_20261227/verify.py).

~~~sh
python3 -I -B -W error values.py --sources-only
python3 -I -B -W error values.py --jobs 8
~~~

The [verifier](values.py) also accepts `--lean`, repeated `--library` arguments and
`--replay-only DIR` for supplied objects. It retains the parent checks, compares
38 additional theorem types with the standalone statements and checks the full
import closure. The [table](declarations.tsv) lists 189 theorems, 98 definitions
and four structures across the 98 new modules. Their individual checks ran at
trust level zero. The dependency audit found only `propext`, `Classical.choice`
and `Quot.sound`. None of the new endpoints uses `GoT.SYM`.

The first isolated build revealed that the statement of the spectral calculus
also requires `GoT.Compat`, `GoT.Lib.Terms` and `GoT.Lib.Spectral`. The verifier
now pins and builds these three sources before the new statement modules.
All 72 standalone statement and support modules rebuilt with identical object
bytes. Replaying the matched objects in the Lean 4.19.0 kernel accepted 2,710
project modules, 10,654 including libraries, 74,921 constants and 1,445 extension
checks. The kernel client SHA-256 is
`690f41f657e224bb47458c35baaeb178ccdb5cc1dd7ff9b9b3b009e56116aa87`.
