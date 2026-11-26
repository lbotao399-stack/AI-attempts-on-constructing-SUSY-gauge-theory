# Independent review of the actual October kernel marginal

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating agent. Author of the
reviewed derivation: curved_scalar agent. This is a distinct internal
AI mathematical review, not external refereeing or compiler verification.

Reviewed file: `october_kernel_positivity.md`, SHA-256
`4e385e4f251c80f460647561b68102a22275fd9851a5bdf5b0aea53229e2a51c`.

I read the entire derivation and independently retrieved the three
original files from `yang-mills-group/YM` at
`b379615f559643d30b49fb2e05e1efb83d755fc8`. Their Git blobs match both
the author's registry and my independently computed local blob hashes:

| Original source under `submissions/openai-20261028/submission/` | Git blob |
|---|---|
| `YM/RG/Block.lean` | `b5b53828c5fb3fe94e1a69a4b0a24625371290ad` |
| `YM/RG/Patch.lean` | `1ba0ee683120d9355e9501b8139a31e8b8b752b8` |
| `YM/Gauge/MatrixGroup.lean` | `9db6c958d7502f354bb0562cec862ac6b7fd2364` |

The source's `price_range` gives the interval from zero to two.
The original penalty is positive. For nonnegative beta, the noise
numerator and its probability-Haar integral both lie between the
exponential of minus twice beta times the penalty and one. Dividing
these bounds and multiplying over exactly four positive bonds per
coarse site gives equation (3) of the reviewed note. Nonnegative
likelihoods sum to one under the original `Branches` hypothesis;
no individual likelihood is assumed positive. Taking their full
convex sum preserves both bounds. Integrating in the normalized fine
Haar measure gives equation (4).

I also checked the exact condition (K) in PR129 at
`f01793f6d1f7635210d5a1b0de8629b5596e675c`,
`n1/research/october_route_20261125/w1_body_soul/README.md`, Section 4.
The source's joint measurability and coarse normalization, together
with the new strictly positive, uniformly-in-V finite marginal bounds,
supply every stated clause of that finite-volume condition.

**Accept the derivation at its stated scope.** It uses the actual
October kernel, original tags and both normalized Haar measures.
The bounds are exponential in the coarse volume. They supply neither
a volume-independent conditional correlation estimate nor a physical
source ratio bound. Admission of the Majorana body to the October
activity class and all interacting trajectory estimates remain open.
No milestone, assessment or score change is justified by this lemma.

No executable proof term or scientific simulation was run for this
review; it checks the original definitions and the displayed analytic
inequalities directly.
