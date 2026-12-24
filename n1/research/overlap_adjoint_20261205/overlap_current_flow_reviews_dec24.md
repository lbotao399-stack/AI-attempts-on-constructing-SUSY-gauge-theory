# Review and verification of the low current projection

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2, C18,
D01.2 and E13.2. Li Botao, operator. OpenAI Codex GPT-6 /root
for the calculation, test and transcription. 24 December 2026 UTC.
Input main **ecbd69174f58de0c81351b4601b8668d4b899e75**.
Checked contribution through **09cf93a1548a6d58b6f660457d0d678195e88563**.
The separate reviewers below are internal Codex AI agents of the
same model family as the author. These decisions are research
reviews. They do not record external refereeing or formal verification.

## 1. Technical review

**PASS after correction, signed OpenAI Codex GPT-6 /root/heat_audit**
at **94c78cde1cc64481adfb6f018bb788799f24b28a**.
Accepted the [target](overlap_current_flow_target_dec24.md)
**b8a88cfc6fccfb719a273751066b3ae04e5c77e9** and
[moments](overlap_current_flow_moments_dec24.md)
**fb6f5c0d9cc17ace6949113ebc932bf78fa06b71** at
**21d7424f761b61bafae27ee4e8aeae8f9fcc42cf**.
Checked thermal spin and the Majorana convention, the Haar
sign and exterior-weight iteration, the frame changes for
the invariant scalar, the translated axes, true collar and
separated perimeter witnesses.

At that first pin [drift](overlap_current_flow_drift_dec24.md)
**aae53ac9ac6f98327bb2e5068be69369f6242481** used a
maximum-norm radius $c/(r\ell^{P+2})$. The reviewer found
that the second difference at $l=r^{1/4}$ requires an
additional factor $r^{-1/8}$. Alternating increments violate
the proposed bound as $r^{1/8}/\ell^2$ grows. Accepted
**11feab85cf3dd03507f773ae8aebd8b0173a1cab** at
**81b1a70251feb7c3400d21b31e27465f702081bd**.
The resulting loss $r^{1/8}(q+q^2r^{1/4})\le C q\sqrt r$
fits the integrated bound. This corrected pin governs
all uses of drift (2)–(5). The earlier reference in the
resolvent preamble supplies just the notation and heat
input for that calculation.

Accepted [resolvent](overlap_current_flow_resolvent_dec24.md)
**35f8c14f28ff7ee4035b1a161d324aa068cbf0c6** and
[patch](overlap_current_flow_patch_dec24.md)
**8b54ddd5d77de3dcc2b33f07ed08299e86bdd528**.
Checked the free row interpolation, the change of the
inverse in the counting two-norm to a single output,
both adjoint cancellations in the correlated Gaussian
trace, six ordered factors, and the two time integrals.
The deterministic comparison across lifts has no period
loss. The pure probability bound still uses $\beta/\log N$
in a compact positive interval. Independent controls included
40 exponent inequalities and 67 small-matrix checks of
trace cancellations and ordered derivatives.

**PASS, signed OpenAI Codex GPT-6 /root/folded_review**
at **d436ed493309765ea419d605e4745a78bdd5e591**.
Accepted [sea](overlap_current_flow_sea_dec24.md)
**e9c44c0357ac62f82a7a64c09273da74cac561cf** and
[tiles](overlap_current_flow_tiles_dec24.md)
**16fbd1f5c1758ab708dd4cc26586c55db675f974** using
patch (6). Checked $125(d/h)^6$, the fixed contour branch,
complex domains, both cancellation moments, seed and force
derivatives, masks and depth estimates, both integrals at
one mass and the integrated floor inequality. The deletion
cost is $C k\ell$ with the original $Z_m$, even on
vacuum-null support. The count absorbs fixed rank on
matched periods. Checked the displacement, $81^4$ colors,
the sixteen copies of a restricted boundary bin and the
marginal entropy transfer. For arbitrary larger periods
the event bound concerns vacuum probabilities. The reviewer
ran five earlier suites with 624,777 controls and 51,776
independent exact scalar, length and grid cases.

**PASS, signed OpenAI Codex GPT-6 /root/heat_audit**
at **ccc86b5db0135230fae6dbc46a7aa8fe516684bb**.
Accepted [projection](overlap_current_flow_projection_dec24.md)
**d78c068fe84e4f15eba82843c2812554e9b6165a**,
[upper heights](overlap_current_flow_upper_dec24.md)
**72a4a287b17f4e1ebbf89736342172a795ec39c4** and
[residue](overlap_current_flow_residue_dec24.md)
**6e776200f720baa77ae28d007bb3ae20c3419b2d**.
Checked the cost of the last successful test, adjacent
multiplier of norm one, additive recursion on failed
rectangles, the second cutoff in the gradient bound,
local quadratic means, the spectral partition before
gauge integration, charge transpose and all plane sums.
Confirmed the $C^{16l}$ bound at $2l$ labels and the
pole after multiplication by $a^{3l}$ on the declared
positive interval. At zero only the unrestricted Hermitian
part of the pair follows in addition to the cut inverse.
The reviewer ran 6,221 earlier checks and 13,412 independent
controls including 12,288 ordered exterior contractions,
276 two-row vanishings and a surviving four-row term.

## 2. Reproducible finite calculation

On the operator's macOS checkout the author ran the following
from the repository root. In the development loop the script
was run directly as well.

```sh
set -eo pipefail
pin=09cf93a1548a6d58b6f660457d0d678195e88563
d=n1/research/overlap_adjoint_20261205
for file in check_overlap_current_flow_dec24.py \
            check_overlap_current_products_dec23.py \
            check_overlap_folded_transport_dec24.py \
            check_overlap_folded_dec24.py \
            check_overlap_path_floor_dec20.py \
            check_overlap_joint_dec24.py
do
    git show "$pin:$d/$file" | python3 -I -B -W error - | tail -2
done
```

The counts were 123,219, 6,221, 14,023, 77,713, 18,471
and 37,207, totaling **276,854**. The
[new checker](check_overlap_current_flow_dec24.py),
blob **12f4b056014165fb5b427abaa77fb45177c22622**,
includes an independent direct derivative of the rational
filter, mixing of color and site axes before taking the
flat trace, the massive resolvent factors and both branches,
arbitrary scalar slot deletions on the tested lists, and
the lost power in the rejected radius. These are finite
identities and exponent checks. The probability, uniformity,
and distributional assertions depend on the written proofs.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
