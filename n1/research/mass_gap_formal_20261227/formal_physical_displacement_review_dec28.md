# Scope review of physical two-site displacement

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs. I reviewed the changes
against [README §4](README.md), [the rubric](rubric.tsv) and
[Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2)
§§4–5 and Appendices B.2 and C.1, TeX lines 783–956, 1608–1633
and 1704–1768, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

## Compatibility of the two local core definitions

**ACCEPT as an identifier change.** I compared
`02572b5110c65ac9852300a02402f3730a8e6d8a` with
`f1ef3c1731e3a569def9076314199fac6cf13a2c`,
`XuGap` subtree `834bb27838fef1f8c2f155de8856f88fb7a753b0`.
Replacing the 30 declaration, reference and report occurrences of
`LocalCore` by `LocalCorePair` reproduces all eight Lean files
byte for byte. The module import stays `XuGap.LocalCore`.
The only other changes are the eight corresponding blob pins in
`evidence.json`. The paired polynomial condition on the action and
formal adjoint remains distinct from the bounded algebra condition in
[GraphAlgebra](XuGap/GraphAlgebra.lean). Earlier scope decisions stand.

| Source | Revised Git blob |
|---|---|
| [ColumnSupport](XuGap/ColumnSupport.lean) | `bf406ccc2306fda7f2e377be852a292d84653f5f` |
| [FieldApprox](XuGap/FieldApprox.lean) | `e355c88910b44c83cd3abb4a82a6652ccdee694e` |
| [LocalCore](XuGap/LocalCore.lean) | `36e9ab8f14f2fe1097ea88f33b8d9645b6e051ab` |
| [LocalReadings](XuGap/LocalReadings.lean) | `1f183d0b345ac96ff67037b87e49defe0c9c5657` |
| [PairedApprox](XuGap/PairedApprox.lean) | `841e5c19762b85b7edbea5fc895b40c8bcc4fe7f` |
| [PlacedCore](XuGap/PlacedCore.lean) | `e2266e7ec31056ec9aee8502a11f5f0afc11d6db` |
| [PlacedLocal](XuGap/PlacedLocal.lean) | `87b086a9feb689ae8c0d0ea19446fd1fec40e93d` |
| [PolynomialColumn](XuGap/PolynomialColumn.lean) | `0a2615ee2eac4af4f16c66e2fc87aea2a8c3a04d` |

## Physical variation and integration

**ACCEPT for conditional supporting results only. No new rubric or lattice credit.**
From the compatibility commit I reviewed the 22 additions at
`b13b3e2a418e12c7413e05bf9c73730bb9b6f2fc` and 11 more at
[`b0a1a5c9a66d56f9a6bdee01422afd4fc78c5fc7`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/b0a1a5c9a66d56f9a6bdee01422afd4fc78c5fc7),
tree `768013f2a8f7e42c20978636261becbee4fdf8a6`,
`XuGap` subtree `67d22c7ddd5876cf5e67e86f9f9448bb39465328`.
All 33 enter the import chain of `PhysicalDisplacement`. I matched
107 unique theorem reports to the existing logs. Only `propext`,
`Classical.choice` and `Quot.sound` occurred. Full replay is separate.

| Source | Git blob |
|---|---|
| [ChartLeibniz](XuGap/ChartLeibniz.lean) | `c9d559b8b1517c310ffb613b05c1745fbae2a7cf` |
| [PairMotion](XuGap/PairMotion.lean) | `6a25fd962d2a15de326dc57e18c75068933fcf5a` |
| [LineVariation](XuGap/LineVariation.lean) | `60294a61dea95d9c64bed1befdbbaec7acdf1803` |
| [LogPrimitive](XuGap/LogPrimitive.lean) | `de3da0e5bc8398a96e2d259854d96f35b9c53225` |
| [ChartSplit](XuGap/ChartSplit.lean) | `7b0d2af87092beb67051afaa62a3e2e8715e641c` |
| [PhysicalDisplacement](XuGap/PhysicalDisplacement.lean) | `1f5969cd1c5317fbc60768de38b5b0cc3dd8271d` |

Two-sided charge compatibility gives graded Leibniz on the finite
transfer sums. The intermediate cutoff grows with the transfer radius.
Only the external charge stays fixed when passing to the norm limit.
For spatial derivatives, the C.1 tails of both differentiated products
are uniform on a neighborhood with a common separation margin.
This justifies differentiation at every noncoincident radius.

Take $x=w/2$ and sites $\pm rx$. With $d=a_x$ defined using the positive
velocity, the ordered odd terms in `lineM` are $d_+a_-+a_+d_-$.
The second velocity reverses the sign from odd exchange. The graded
variation still has a minus on each second factor. The gradient terms
cancel as in B.2. Both primitives acquire the factor $r$ in log radius.
The centered split leaves no isolated $rb$ term.

At each $c>0$, `MultipletChart.physical_identity` retains both current
translates at radius one, adds the integrals up to $\log(c^{-1})$ and
subtracts the centered endpoint at $c^{-1}$. The added gradient
primitive is linear in the dotted spinor for fixed sites and scalar.

The hypotheses still include `Centered`, the single-point descent
and curl in `MovingSite`, and the unit matching equation. Its remainder
$Y$ is unrestricted. A physical application must identify and bound
the matching terms, use a common $K$ across the required directions,
supply the normalized frame and nonzero condensate, and control the
shrinking-energy limit. For later odd localization, `SingleParity`
specifies a multiplet component while `approx` returns the parity
of its sector label. Their agreement needs justification there.
This review leaves the collision, boost estimates and H1 assembly open.

Signed 2026-12-28 00:10 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
