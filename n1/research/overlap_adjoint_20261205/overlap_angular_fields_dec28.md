# The angular product and first descent on the physical energy cuts

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · H1 and U1 · 28 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
Input `d7ebde1970d4f4e2751d8981480fbb55891721dd`.
The result is a conditional continuum implication for the quadratic case of
[Kai Xu, v2](https://arxiv.org/abs/2612.20720v2), source SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`,
lines 774–920, 1610–1696 and 2070–2112.

## What is derived

[AngularGap](FieldMatch/AngularGap.lean) states the full implication, including
the section arguments. The scalar field $S$ has vacuum value $v$. At nonzero
Euclidean time difference, [EuclideanLimit](FieldMatch/EuclideanLimit.lean)
and [MixedPair](FieldMatch/MixedPair.lean) remove the middle energy cut
in operator norm at fixed external energy. The ordered argument in
[PairAngles](FieldMatch/PairAngles.lean) uses positive time separation
and spatial displacement **from the later site to the earlier site**.
Relative to the literal sites $X\pm rw/2$, reflect the three spatial
coordinates of the direction $w$. This preserves the normalized sphere
average. Directional coefficients and error bounds must use the same
choice. The equator is null for [this measure](FieldMatch/PairSphere.lean).

Use the phased odd variation $q$, Xu's descendant $a_\mu$ and translation
generator $P_\mu$. Let $U$ be the middle multiplier. The commutators
with $U$ vanish by [spectral transfer](FieldMatch/BorelAction.lean).
The first descent on the retained polar component follows from
$qS=0$ and $qa_\mu=i[P_\mu,S]$. In [OrderedDescent](FieldMatch/OrderedDescent.lean),

$$
\begin{aligned}
q(a_\mu US+SUa_\mu)
 &=i(P_\mu S-SP_\mu)US+iSU(P_\mu S-SP_\mu)\\
 &=i[P_\mu,SUS].
\end{aligned}
$$

The outer multipliers intertwine the same actions on their energy cuts.
Take the middle limit first. Integrate the identity under the separate
[scalar](FieldMatch/PairRemainder.lean) and
[odd](FieldMatch/DescendantWord.lean) remainder bounds. The scalar bound
requires an integrable directional majorant whose integral tends to zero
on each external band. The scalar vacuum entry is $v^2$ by
[chiral factorization](FieldMatch/ChiralFactor.lean) and
[PairVacuum](FieldMatch/PairVacuum.lean), before the finite part.

The common finite part extends ordinary limits on coefficient functions.
[PairPart](FieldMatch/PairPart.lean) tests the unsubtracted angular mean
against the whole continuous dual of each cut. The same odd local primitive
works at every energy. [MagneticGap](FieldMatch/MagneticGap.lean) identifies
the magnetic coefficient $\xi=v^2>0$ and the physical joint spectral measure.
The conclusion gives one $d>0$ such that the Hamiltonian $H$ in the given
sector, its unit vacuum $\Omega$, and every nonzero joint spectral point
$p$ satisfy

$$
H\Omega=0,\qquad \mathbf1_{[0,d]}(H)=|\Omega\rangle\langle\Omega|,
\qquad p^0\ge0,\qquad (p^0)^2-|\mathbf p|^2\ge d^2.
$$

The proof uses both parities. It gives no numerical value for $d$.

## Remaining hypotheses

The sector, cyclicity, energy and domain laws, graph-corner locality,
charge, Lorentz and spin identifications, compact stress and axial-current
laws, normalized unit, neutral exactness and magnetic comparison remain
inputs. Smooth-core commutation alone does not give graph-corner locality.
[PhysicalMotion](FieldMatch/PhysicalMotion.lean) assumes displacement of
the descendant. The general angular expansion has its own measure and
evaluation. [PhysicalExpansion](FieldMatch/PhysicalExpansion.lean) still
requires the oriented Wilson readings, tensor bounds and weighted primitive
data. The first descent above does not prove the two-odd-factor displacement
identity. Neither H1 nor U1 is closed.

The intended application retains the massless adjoint Majorana half-overlap,
periodic links, four antiperiodic spin axes, fixed smooth collar, zero angle,
trivial imposed center, positive exponent, fixed orientation, every
saturation and the original signed denominator, with the cutoff limit at
fixed selected period before the period limit. Realizing the inputs in
this prescription and selecting a physical pure sector remain open.

## Reproduction

Use a local repository with the following Git objects and Python 3.12 or
newer. Build the locked dependencies of the Xu package, including Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.

| Source | Commit |
|---|---|
| Physical fields | `7b72523421c6cbf519dd818ef1742df0d329fef5` |
| Operator transfer | `03b11175347e48548a4370d8c6b165182f017add` |
| Strict spin | `ce5ad8dd8c53563b3724c22ac87cefa64a8a72f8` |
| Matching proofs | `67119e034ca970ad86e4a94dcd965d4cdb1a6f60` |
| Archive isolation | `9a75e9f9fc97d66b39cc0983fb627f13f29052a5` |

From the repository root, with fresh outputs, run

```sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/FieldMatch/verify_match.py"
out=$(mktemp -d)
python3 -I -B -W error "$driver" "$out/sources" --sources-only
(
  cd n1/research/mass_gap_formal_20261227
  lake env python3 -I -B -c '
import os, sys
from pathlib import Path
here = Path(".lake/build/lib/lean").resolve()
os.environ["LEAN_PATH"] = os.pathsep.join(
    p for p in os.environ["LEAN_PATH"].split(os.pathsep)
    if p and Path(p).resolve() != here)
os.execv(sys.executable, [sys.executable, "-I", "-B", "-W", "error", "-u", *sys.argv[1:]])
' "$driver" "$out/native" --jobs 2
)
cat "$out/native/union/verified.json" "$out/native/verified.json"
```

The [union driver](FieldMatch/verify_union.py) extracts the 33-module
operator revision in a local shared clone. At `59415553`, the separate
[operator graph](OperatorTransfer/README.md) has a different `MagneticGap`
and `XuGap.EnergyUnits.gap_of_magnetic_fields`. Keep the two library
paths separate. Only the matching version occurs in this replay.

The initial clean [union](FieldMatch/verify_union.py) run used two workers.
I then ran [verify_match.py](FieldMatch/verify_match.py) with `--union`
pointing to that trusted local output and one worker. A local object
manifest cannot authenticate its own origin. The default command above
rebuilds both stages. Lean 4.19.0, commit `6caaee842e94`, `-j1 --trust=0`.
The 6,485 reports use only `propext`, `Classical.choice` and `Quot.sound`.

| Checked graph | Modules | Reports | SHA-256 of inputs | SHA-256 of audit |
|---|---:|---:|---|---|
| Union | 1,267 | 6,219 | `9ffe194a6945ec11639c35298f9eae103f8d6d7d9083fcb3dcb373d63b6069e0` | `45fab8b1b1f62dea831e3387c660b10059b86a992b8bfa1b36474a04cbb44bcf` |
| Matching extension | 83 | 266 | `eb0926c37f5640160a74b609ed9135e01ab574a92cb3970465c8f371fd3981fb` | `5d93e5e99fc769a6587cc644f08dfbcb278004cfae4be6ec395159f6d33ef37d` |

Separate same-family internal AI scope reviews by OpenAI Codex GPT-6
/root/heat_audit cover the [multiplet](field_match_review_dec28.md),
[magnetic comparison](magnetic_fields_review_dec28.md) and
[angular product](angular_fields_review_dec28.md). They make no grade
change.

The [archive review](archived_operator_review_dec28.md) records the earlier
worktree-dependent replay failure, the repair and the identical input plans.
