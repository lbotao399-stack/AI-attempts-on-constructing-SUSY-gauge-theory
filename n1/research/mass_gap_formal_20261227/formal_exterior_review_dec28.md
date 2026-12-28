# Scope review of collision moments and exterior states

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

**ACCEPT for conditional supporting results only. H1 and U1 remain open.
No score or lattice credit.**

I reviewed the 20 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `e0aeb849578ecc68aa260a9627ee2b310eb9710c` via
`6a2e26b2bd4a0494c3b7d066949122e0aa215fb0` through
[`97040593f3621f78978996336b0d471eb478a7ec`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/97040593f3621f78978996336b0d471eb478a7ec),
tree `e69a6f4daba7e8f7eb714b272de6a83a9a1d123f`,
`XuGap` subtree `86eb4217ecac0b6afa7878e0fc142ba5ec1f142a`.
All feed `ExteriorGap`. The 45 distinct theorem names and axiom
requests match the supplied direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
section 8 and Appendices A.1, B.2–B.3 and C.1, especially TeX lines
1203–1213, 1257–1266, 1610–1623, 1634–1684 and 1708–1722, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [AngularError](XuGap/AngularError.lean) | `900ce854990a8e64abc953b5f5b6ee36482d14d6` |
| [AngularMonomial](XuGap/AngularMonomial.lean) | `65559a351bcb49a371c1446859c5db9bf288a572` |
| [BufferBound](XuGap/BufferBound.lean) | `0f2971e8a5085efd22861c570f706cf68f0fee14` |
| [BufferSymbol](XuGap/BufferSymbol.lean) | `2feb879f385946efb8834c2fe41c93448eeae2da` |
| [BufferedState](XuGap/BufferedState.lean) | `593143365140eb995d4e7cfc9606c17ffba12a34` |
| [CollisionList](XuGap/CollisionList.lean) | `b84d453669584065297ab1cfcf789070b446a37b` |
| [DenseProbe](XuGap/DenseProbe.lean) | `50444b3b282d7e25681f9eb049d1dc008120ce10` |
| [DetectParity](XuGap/DetectParity.lean) | `1f8e880f49b794e27151823d097712b1fe6d4222` |
| [DetectSmear](XuGap/DetectSmear.lean) | `15e0607b5a3951b06d97d4af91fb16f5b40ac8a9` |
| [DisplacedDegree](XuGap/DisplacedDegree.lean) | `f649d11c0a17375d560908d64c463c821583c996` |
| [EuclideanError](XuGap/EuclideanError.lean) | `3525f83d807007fd5aa18ca3aa0fab020bb0ecc3` |
| [ExteriorGap](XuGap/ExteriorGap.lean) | `bb78042157094cebbf604911431520f6655c4eb6` |
| [ExteriorStates](XuGap/ExteriorStates.lean) | `37d366da5c04d82c9e7ccd92fd09287abce870db` |
| [IntegralGap](XuGap/IntegralGap.lean) | `36e35b977e7781a27b453b136fe7369bbbef636a` |
| [IntegratedError](XuGap/IntegratedError.lean) | `ca3b15922b6be2f32b1a6b99713695305fa17e1c` |
| [ModeDegree](XuGap/ModeDegree.lean) | `921363610fd320e08c0fd547e961ab9d7ade9a65` |
| [MomentExpansion](XuGap/MomentExpansion.lean) | `3022a740a72e4d8f91b78603359be1a467834466` |
| [MomentGap](XuGap/MomentGap.lean) | `f97c0ebd407534283adbed5a0e464ca138523506` |
| [ProbeSpan](XuGap/ProbeSpan.lean) | `1286a4abf16af68f71ffd002126f98daeaaf4b57` |
| [SmallMoments](XuGap/SmallMoments.lean) | `5b2b6317c5951c0ac976b4c21a20ae7f1b4ea821` |

## Angular tests

Write $r=e^{-t}$ and let $N$ be the maximum degree of the polynomial
table. The constant, scalar and current tests use degrees through $N$.
The Poisson dual test remains in the mode space. Its coordinate velocity
adds one linear factor. Thus degrees through $N+1$ suffice for the
gradient, curl and two-current terms. Each receives exactly one $r$,
with the half and Wick phase in the test at $t=0$. Both orders of
distinct insertions are retained. The finite count concerns monomials.
The spinor variables and spectators remain quantified.

On every sufficiently small sphere the error is the actual difference
of the two-site observation and the predicted one-point coefficient.
Continuity there ensures integrability. The absolute angular integral
times the test supremum controls each moment. The assumed power bound
may depend on the pair and spectator. It suffices after weighting by
$r$ for displaced words. The weaker moment version suffices directly.
Neither bound follows here from estimates at individual fixed directions.

## Detection and its physical scope

The unit buffer is $e^{-H}$ on the physical spectrum. Each smooth
seminorm of order $m$ costs at most $e\,m!$ times the starting Hilbert
norm. Sesquilinearity extends agreement to the complex span of the
chosen states, then continuity gives agreement on all buffered pairs.
The inverse buffer is bounded on each fixed cut. Exhaustion in smooth
seminorms recovers the origin forms. Translation gives compact smears.
Grading and the real test coverage recover every test label of the
point multiplet. This proves detection without a uniform inverse bound.

`ExteriorStates.field_words` proves totality for compact-smear words.
`ExteriorStates.buffered` remains a separate hypothesis. For each
pair in a total family the buffered one-point functional on all field
labels must lie in the algebraic span of the spectator evaluations.
Cyclicity alone supplies no such identification. A physical application
must identify these evaluations and the two-site data with the same
separated Euclidean correlators and justify their Ward laws and
expansion. No continuation theorem for arbitrary exterior states is
proved here.

The two gap implications retain the angular and covariant tensor data,
the matching spacelike estimates, chiral and rotation identities,
stress normalization and locality on one sector. The scope of the
remaining inputs against section 8 needs separate review for H1.

Signed 2026-12-28 05:46 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
