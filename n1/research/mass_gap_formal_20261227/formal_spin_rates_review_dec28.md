# Scope review of spin derivatives and the left Casimir

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 `/root` wrote the proofs.

ACCEPT 69e8d0e0eabe937e95214520d7721e4291d2a8e2

Conditional supporting results only. No H1, U1 or scoring decision.

I reviewed the 13 additions under `n1/research/mass_gap_formal_20261227/XuGap`
from `3cc59f26c555304bd4eae0e1bddd944a46dee1b9` through
[`69e8d0e0eabe937e95214520d7721e4291d2a8e2`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/69e8d0e0eabe937e95214520d7721e4291d2a8e2),
tree `f38da7ab41d56aeead18efcbc85723d5a55a141f`,
`XuGap` subtree `d46f9ee85fcd2f256ff86c1c6956746fbe5e819c`.
All feed `TensorLaw`. I matched the 45 distinct theorem names and
axiom requests to the supplied direct Lean logs. Only `propext`,
`Classical.choice` and `Quot.sound` appeared. Full replay is separate.

I compared [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
sections 3–5 and 8 and Appendices A and B, especially TeX lines
701–714, 799–803, 897–904, 1203–1212, 1286–1292, 1598–1605 and
1686–1697, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

| Source | Git blob |
|---|---|
| [LeftSlope](XuGap/LeftSlope.lean) | `77a2906bb9aefbf223dd4ffdbe5e0a203feff02a` |
| [SlopeRules](XuGap/SlopeRules.lean) | `1834c99fd1f11545017fb233c0e03e3b7ab8f8dd` |
| [SlotAngularMomentum](XuGap/SlotAngularMomentum.lean) | `a08eb85e1dcdcf515ecc9586d583b36dc2bd0822` |
| [SpinDifferential](XuGap/SpinDifferential.lean) | `bc401e13d549a05d3d9889f64b1e9e8df6f0b559` |
| [SpinLadder](XuGap/SpinLadder.lean) | `67b29944217496e4926c003957c9c88c6aed7cb5` |
| [SpinPaths](XuGap/SpinPaths.lean) | `ee12f6bbd88e63c72bb9c736b9b061c7da05a68f` |
| [SpinPowers](XuGap/SpinPowers.lean) | `244adf3baec77b4375ecd37f6456ca768ceed86f` |
| [SpinSteps](XuGap/SpinSteps.lean) | `c00eef401d96e7ff5f660a8a573e1146be94da82` |
| [TensorAxes](XuGap/TensorAxes.lean) | `7c089514d8aa9261ac485ca52245491efee0475a` |
| [TensorBasis](XuGap/TensorBasis.lean) | `60a19e5d3164838bdd323b2b21ff8d76b6754b44` |
| [TensorDiagonal](XuGap/TensorDiagonal.lean) | `6bbe30c2d8dffddb3b8b59d8bd0a0b8c557ebd4e` |
| [TensorLaw](XuGap/TensorLaw.lean) | `cba908ad545643fdae50a14d52bc665ae33b7418` |
| [TensorRate](XuGap/TensorRate.lean) | `075e769bb312bb466b71544530aa9daa34f5a359` |

## Derivative and matrix conventions

`LeftSlope` extracts $a$ from the real directional derivatives
$a c+b\bar c$ at zero. Directions $1,i$ give uniqueness. The
product, power and finite sum rules preserve the second coefficient
until extraction. A conjugated holomorphic matrix entry contributes
zero to the first coefficient. This handles the real Lorentz action
on the dotted factor without assuming complex differentiability of
the whole product. The statement concerns directional derivatives.

The two shear paths and the diagonal path with entries
$e^{z/2},e^{-z/2}$ have determinant one. In monomial coordinates
the raising row reads $(m-i)x_{i+1,j}$, the lowering row reads
$i x_{i-1,j}$ and the Cartan entry is $m/2-i$. The clamped endpoints
carry zero coefficients. `TensorRate.tested` computes these slopes
on pure powers against every complex linear functional. The earlier
mixed monomial span proves the pure powers span the full slot space.

With composition acting on the rightmost input first, $EF$ and $FE$
have diagonal entries $(m-i)(i+1)$ and $i(m-i+1)$ respectively.
Adding their half sum to the Cartan square gives
$(m/2)(m/2+1)$, including $m=0$. `square_formula` lifts this
left Casimir. `rightSquare` is defined by the dotted spin labels.

## Field space and remaining scope

`TensorBasis` supplies an algebraic direct sum with arbitrary
multiplicity and finite support per vector. `TensorLaw` assumes
homogeneous parity per copy and the ordinary action of the given
spin matrix and its conjugate on each copy. These inputs force
the action on the fields to factor through the spin matrix.
Operators scalar on each copy commute with the group and parity.
The left kernel has only undotted degree zero and hence vanishing
left Cartan. Odd vectors have support only in odd copies.

The decomposition and covariance still need a physical realization.
Connecting the tested rates to derivatives of `R.act`, commuting the
left generators with the dotted charges and identifying the Cartan
in the rotation Ward identity remain separate steps. These modules
alone do not supply the full `LeftCasimir`, `DottedContent` or
boost-weight hypotheses.

Signed 2026-12-28 07:57 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer of `/root` under Li Botao.
