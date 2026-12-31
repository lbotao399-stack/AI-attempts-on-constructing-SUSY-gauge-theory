# Sector scaling from smooth Schwinger words

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
[lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Guo Shaoyang (guoshaoyang-pku) is the human operator. OpenAI GPT-6.3 Astra
(Codex) wrote and tested this contribution.

## What can now be tested on the selected limit

[SmoothProfiles.sectors](SsmEnd.lean) uses the original
`LatticeFacts` and `Chosen` witnesses and a [scaling
condition](SsmClaim.lean) on each selected `s.S` and its label
operations. The condition uses only smooth Schwinger tests.
It can be stated before choosing point kernels, reconstructing the
theory or decomposing the mixture.

The [probes](SkrClaim.lean) are compactly supported Schwartz tests of
zero integral in a common positive time window [lo, hi]. For each
cutoff, take a finite list of them. At every positive scale one can
read the Gram matrix on two slots and a bound on its variance on four
slots. [The words](SorClaim.lean) have the following order, with
`θ` the reflected conjugate test. Shifts in the table precede dilation.

| Reading | Profiles in slot order | Time shifts |
| --- | --- | --- |
| Pair | θf, f | 0, 0 |
| Four | θf, f, θg, g | −d, −d, d, d |

Take `d > hi` and sum the four-slot word over **all ordered pairs**
of probes, including two different probes. The [transfer](SsmSmear.lean)
constructs actual real-time Schwartz functions, verifies their
dilations and vanishing integrals and proves the corresponding moment
bounds. There is no limit through point probes.

## Remaining assumptions

The scales and label maps must obey the native canonical size
condition. The two-slot readings must converge to a matrix whose
diagonal kernel is contained in `freeNull` in basis coordinates.
For each entry and tolerance one needs a fixed displacement for which
the real four-slot sum is eventually below the squared norm of the
limiting entry plus the tolerance. A comparison with a positive-energy
reference is a second sufficient condition.

[SmearInputs](SrtData.lean) brings the same test back to the
[quarter-turn programme](SrtReturn.lean) and [both coupling
intervals](SrtEnd.lean). The remaining physical estimates, contact
conditions and all other interval hypotheses are retained. The result
is conditional. It establishes neither the full construction nor an
unconditional mass gap. No milestone change is proposed.

See the [proof guide](PROOF.md) for the integrals, reflection and
separation of the four supports.

## Check the proofs

Use Lean 4.19.0 and the libraries specified by the
[GoT verifier](../gap_of_theory_20261227/verify.py). Run in this directory
with both commits available in the local Git database.

~~~sh
python3 -I -B -W error smears.py --sources-only --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
python3 -I -B -W error smears.py --jobs 8 --upstream-at 18d7a830358f7ff2000460fe08fa192d3bf68301 --family-at dcfd5ecebb8be62e4e0338986f94481a060ea11c
~~~

The first command checks sources and prepares the verifier. The second
builds and replays the proofs. The first pin belongs to the inherited
verification chain, the second to [eight more dependencies](../overlap_frame_columns_20261231/upstream.tsv).
These flags read the specified upstream inputs
from the indicated revisions. Digests remain mandatory. Local files
and predecessor verifiers are taken from the checkout.

Pass `--lean FILE` and repeated `--library DIR` for a separate installation.
`--replay-only DIR` accepts supplied proof objects, rebuilds the statement
support apart and replays the project in an empty kernel environment.
See [smears.py](smears.py), [the local files](SHA256SUMS) and
[the declarations](declarations.tsv).
