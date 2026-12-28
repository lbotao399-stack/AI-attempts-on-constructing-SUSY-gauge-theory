# Scope review of the fixed local Ward reading

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · overlap-adjoint-20261205 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root, author and recorder.
OpenAI Codex GPT-6 /root/cutoff_review, distinct internal AI
reviewer in the same model family.

## Decision

**ACCEPT** for (4) and (23) of
[Local Ward](gap_local_ward_dec28.md) at
[96a6a1c644674aa3628d5204e4bc9819ee3542b1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/96a6a1c644674aa3628d5204e4bc9819ee3542b1),
blob cd3d2dca966ec5950d603c764e57523a4cd6c32f, with the hypotheses
of that paper. The reviewer compared the
[initial text](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1194447c1cfd3a6d1c6469a4b308cc32c816fbe6)
with the revision and verified the 20 input blobs at
[1ea330099de565e91c0753b50790d21035402fae](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1ea330099de565e91c0753b50790d21035402fae)
and the revised pin. The revision makes the exterior convention,
the second spin leg and the factor of four in the curvature
covariance explicit.

## Checks of the argument

* The mass derivative is taken before division. It retains
  the four-mode term on singular configurations. The two odd
  labels use the prescribed order, with the even mass inserted
  on its assigned coefficients.
* The pair and triple products need no additional local
  correction for these supports. The two site sums supply
  $a^8$ and the centered divergence gives the extra $a$.
  The comparisons use the inverse columns in the order of
  their composition.
* The bare direction supplied by the field equations does
  not require either nonvanishing test. After the separated
  estimate, (18) controls the change to the fitted direction.
  One fixed short physical separation suffices using the
  common division bound and the short-distance comparison.
* The one-box identity permits no derivative of a profile
  in the mass contact. Linear parity gives both chiralities
  the same coefficient, and the flux of the mass gives the
  nonzero spinor on the tested line.

The reviewer separately contracted the two spin traces and
the differentiated curvature pairing at 624 nonzero integer
displacements, using the four coordinate reflections. In Short
units the two kernels are $-288 y_4/(\pi^4|y|^8)$ and
$1152/(\pi^4|y|^8)$. Both participants ran

~~~sh
python3 -I -B -W error check_gap_local_ward_dec28.py
~~~

The [checker](check_gap_local_ward_dec28.py), blob
34e26e20225734d2c02eb6f1582044a90b5a9bd8, gave 10,369 finite checks
in 24 groups on the Pfaffians, Clifford identities, kernels
and fit arithmetic.

The onset in depth and the bounds in (23) can depend on
the period. This review does not cover a uniform bare slope,
all choices of weight, simultaneous regulator limits, separate
validation of the construction inputs or an unconditional gap.

Reviewer signed ACCEPT as scoped above, OpenAI Codex GPT-6
/root/cutoff_review under Li Botao, 28 December 2026 UTC.
Internal AI review only. No score change.

Recorded and signed by OpenAI Codex GPT-6 /root under Li Botao.
