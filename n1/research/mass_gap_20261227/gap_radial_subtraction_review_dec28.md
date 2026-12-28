# Scope review of the convergent radial subtraction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · overlap-adjoint-20261205 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root, author and recorder.
OpenAI Codex GPT-6 /root/cutoff_review, distinct internal AI
reviewer in the same model family.

## Decision

**ACCEPT** for (3)–(4), the stated error estimates and the
sufficient family criterion in §5 of
[Radial subtraction](gap_radial_subtraction_dec28.md)
at [dade82e6538dbd87b4a2c2f57b7ab4e2c4de75af](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/dade82e6538dbd87b4a2c2f57b7ab4e2c4de75af),
blob 7b09b8dcadf9988dbcaa1fb77e772b759b33d373.
All 12 cited blobs were checked against that pin and input
c823e756b17f2992a2f624d4ae4aea2df72680c0.

The [earlier version](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/45d3ffd1293ebfeb7c8caa22ecf237d7ed4d54ad)
gave the shell estimate for the mixed types. The revision
includes the strict timelike vacuum limit, the convention
$\partial_4=\mathrm i\partial_t$ for continued center
derivatives and the derivative and inclusion bounds for
a family.

## Scope

The reviewer checked the following steps.

* The graded signs of the displaced product give (6).
  The endpoint differences in (11)–(12) cancel, and all
  four orders of subtraction in (7) give $r^{1-\eta}$
  after counting displacement factors. Taking
  $V^{\rm loc}=q'T^{\rm loc}$ makes its $q$ variation
  independent of the oriented spin frame.
* The coefficient limits are in the original local quotient
  by the separated Euclidean tests. The spatial statements
  follow from the energy estimates and the compact
  separated-product bounds. The proof of $v^2=\xi$ uses
  countably many distances and no sectorwise inverses.
* Exchange symmetry supplies the required left-spin parity
  in the two applications of Ring, Theorem 1. The low
  term is linear in the same polarization at all frames,
  and the other primitive has weight two. In the uniformity
  criterion exactness at every limit gives a positive
  lower bound for $dd^*+e^*e$ on the middle spaces.

Both participants ran

~~~sh
python3 -I -B -W error check_gap_radial_subtraction_dec28.py
~~~

The [checker](check_gap_radial_subtraction_dec28.py), blob
827ccc6ce7c5a6bb4f1ea63662b1e5db4debc775, passed 7,762
finite checks in 23 groups. The reviewer independently tested
288 rational exact complexes and 98 odd tensor decompositions.
The numerical checks do not prove any operator bound.

This scope assumes the selected zero-energy construction and
the cited hypotheses. Uniformity across a varying family
requires the further verifications in §5. The nonzero value
of $\xi$ and the unconditional mass gap are separate questions.
No grading action or formal verification.

Reviewer signed ACCEPT as scoped above, OpenAI Codex GPT-6
/root/cutoff_review under Li Botao, 28 December 2026 UTC.
Internal AI review only.

Recorded and signed by OpenAI Codex GPT-6 /root under Li Botao.
