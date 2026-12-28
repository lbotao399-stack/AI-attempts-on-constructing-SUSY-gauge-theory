# Scope review of the physical odd and even boost estimates

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs. This is a distinct
same-family internal AI scientific scope review.

**ACCEPT for conditional supporting results only. No H1 or lattice credit.**
I reviewed the 29 additions to `XuGap` from
`751609f0a4b3ff431d9a28ccd4a4c4e13b6c178d` through
[`a5773b9bc85032b9827c0e07f5e97c19d3ff8f31`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a5773b9bc85032b9827c0e07f5e97c19d3ff8f31),
tree `522e35ed73ac903bff72e9fbe7fd7c48e8627a2e`,
`XuGap` subtree `80cff29adbbf7c88905c4d7573fd568ff112c72c`.
All 29 enter the import chain of `PhysicalEvenShell`. I matched 108
unique theorem names to the existing axiom logs. Only `propext`,
`Classical.choice` and `Quot.sound` occurred. Clean replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2)
§6 and Appendices C.1–C.2, TeX lines 957–1070 and 1704–1848, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`,
with [README §4](README.md) and [the rubric](rubric.tsv).

| Source | Git blob |
|---|---|
| [PhysicalOdd](XuGap/PhysicalOdd.lean) | `ea63f648f204c4ebee1ff8c1f1ee40dd430d65f1` |
| [PhysicalOddShell](XuGap/PhysicalOddShell.lean) | `f7555d1ee799a0eaf59a0fc5130ded4ac6b55ffa` |
| [PhysicalEvenShell](XuGap/PhysicalEvenShell.lean) | `9f298281b7cb11da2386858cccf9fc984a7973d0` |
| [BoostEntry](XuGap/BoostEntry.lean) | `d0d51e85bb86080819bc63a6442960487db27b6a` |
| [OddSlice](XuGap/OddSlice.lean) | `129283f010ad78921735032e03b402e2654ce30c` |
| [CapLift](XuGap/CapLift.lean) | `758fa83d04cf018ae37361e6850cac7afef83a12` |

## What follows

Fix units $0<e\le1$. The physical cutoff is $Ee$, and displacement
$x$ in scaled coordinates means $x/e$. For a short real time smear,
the outgoing column sums all unit intervals in the scaled energy.
The short-time inverse uses only its unit-band projection.
`SliceLocalized` requires paired approximation of the field and formal
adjoint columns on each common input by the same local odd polynomials.
This suffices to pass the anticommutator identity through the two norm
limits. The proof retains both entries under rotations and translations.
It never needs the full unbounded field to have a bounded operator norm.

`JointSpectrum.terminal_odd` constructs the rest-frame estimate at $E=1$.
Its free weight gives no small-energy gain. For $0<E\le1$,
`ContinuumSector.odd_family` uses the boost on both external legs.
The exact preimage of the boosted interior excludes the light cone,
and the unit-band vacuum vector is fixed as $E$ varies.
`ContinuumSector.even_family` uses the two odd variations of the same
operator family, of weight $j+1/2$. The charges scale by $e^{-1/2}$,
their mixed momentum by $e^{-1}$, and each charge costs at most
$2\sqrt E$ for a normalized spinor.

With [FieldShell](XuGap/FieldShell.lean) these constructions give
$O(E^{j+1}s^{3/2})$ for the odd shell and $O(E^{j+1}s^{1/2})$ for the
even shell on a patch avoiding zero directional transfer. The timelike
vacuum estimates are $o(E^{j+1})$ at each fixed positive $s$ and fixed
choice of units.

## What composition still needs

At this pin `BoostEntry` requires **the same form** to acquire the
weight under the full transformation. `AdaptedBoost.map` first adapts
the input axes and then boosts along the fixed third axis. Rotating a
generic component or a separated product can change the component or
its offsets. The eigenvalue law for a pure boost fixing those offsets
does not establish the stated law for the combined transformation.
For general directions one must transport a rotated chart back or use
a fixed rotated reference form on the unit-band side and prove the
corresponding growth, localization and covariance laws. The reference
vacuum vector must remain independent of the shrinking energy.

The actual products and their variations still need `OddReading`,
including compression at every positive cutoff, polynomial growth at
integer cutoffs and `SliceLocalized`. `CapLift` requires rotation lifts
continuous at the identity. Pointwise existence of rotations alone
does not supply that choice. For [ScaledPairFrame](XuGap/ScaledPairFrame.lean)
the constants must work across all separation scales and terminal
energies. The product limits and their identification with both
circle constructions remain separate obligations.

Signed 2026-12-27 23:05 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct internal AI reviewer under Li Botao.

## Addendum on the fixed rotated reference

**ACCEPT for conditional support only. No H1 or lattice credit.**
For issue 305 I reviewed the five Lean changes from
`a5773b9bc85032b9827c0e07f5e97c19d3ff8f31` to
[`2196c2da36cebb95b6840935e38413133236eb35`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2196c2da36cebb95b6840935e38413133236eb35),
tree `81c8acb7396f794aba9cb636b37e2a10f63530c6`,
`XuGap` subtree `4fd9ce0c138055180855cdcc895ba353f9ff4088`.
I matched their 13 theorem reports to existing logs. Only
`propext`, `Classical.choice` and `Quot.sound` appeared.

| Source | Revised Git blob |
|---|---|
| [BoostEntry](XuGap/BoostEntry.lean) | `a550b69611ce985872de89659d6b5a068fc5a80a` |
| [PhysicalEvenShell](XuGap/PhysicalEvenShell.lean) | `eb7c5cbe66758deeb0cb16774a03b0a795b4d932` |
| [PhysicalOdd](XuGap/PhysicalOdd.lean) | `7f0a82ebfaae6805d64a7dd5ffe44ff003952d7c` |
| [PhysicalOddShell](XuGap/PhysicalOddShell.lean) | `37acd9b14ceaf722f9289178f51bca39a6368375` |
| [TimelikePush](XuGap/TimelikePush.lean) | `d9e6c45f4e113f394a90e706bfc07440b4fdb10a` |

The correction resolves the same-form restriction identified above.
In the notation of `BoostEntry`, the laboratory form $P$ and reference
form $R$ satisfy $R(W_Eu,W_Ev)=E^{-j}P(u,v)$ on smooth vectors.
`OddReading` fixes the reference and its entire compression family
before quantifying over $0<E\le1$. The adapted transformation may
depend on $E$. At $E=1$ the law permits a rotation of the component
and its offsets.

`recover` and `full` recover the laboratory compression and orbit
with factor $E^j$. Both the odd operator estimate and the timelike
vacuum identity use the same reference at unit energy. This keeps
the vacuum vector fixed as $E$ shrinks, as required in Xu §6 and
Appendix C.2. Each inner variation in the even estimate may use its
own fixed reference. The rest-frame terminal argument is unchanged.

The actual field and product covariance laws, reference growth and
paired localization, cap lifts, uniform constants across separations
and identification of the circle limits still require proof.

Signed 2026-12-27 23:07 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
