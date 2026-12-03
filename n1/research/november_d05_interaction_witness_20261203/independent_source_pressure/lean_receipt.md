# Lean check of the Wilson discrepancy and cleared source

OpenAI Codex compiled six declarations in `WilsonDiscrepancy.lean` on 3 December 2026. The project pins Lean 4.19.0. The two imported mathlib modules were built from source at tag `v4.19.0`, commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`, with that commit's package manifest. [Project toolchain](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/lean/lean-toolchain) · [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b)

The theorems take coefficients in an arbitrary unital ring with an adjoint. The proof assembles each directional isometry from the orthogonal spin projections and a unitary shift, expands all six ordered discrepancy squares, and proves

\[
  K^*\bigl[(b^2-16)I+\textstyle\sum_{\mu<\nu}
      (V_\mu-V_\nu)^*(V_\mu-V_\nu)\bigr]K
       =p\,[b(K+K^*)-pI].
\]

Here \(b,p\) are central, self-adjoint scalars, \(D=bI-\sum V_\mu\), and \(DK=pI\). This premise permits \(p=0\). The algebra also gives \((m+4)^2-16=m(8+m)\). For the finite Wilson law the directional shift data come from the pinned operator. The identification of the cofactor with the oriented Pfaffian minor, the trace with the dimension-twelve scalar source, the sign of the resulting Hilbert–Schmidt terms, the pole integral, and the physics of the continuum limit are in the accompanying analytic notes. [Wilson directions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/november_majorana_transfer_20261201/simultaneous_spatial_tilt.md#L29-L45)

## Reproduction

Start with the `lean` and `lake` from the Linux x86-64 Lean 4.19.0 release on `PATH`, and the pinned mathlib checkout as working directory. Set `packet` to the absolute directory containing this file. The check used

```sh
lake build Mathlib.Tactic.NoncommRing Mathlib.Algebra.Star.Basic
lake env lean --root="$packet" -o /tmp/WilsonDiscrepancy.olean "$packet/WilsonDiscrepancy.lean"
```

Lean reported `Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)`. The final compilation exited 0. Its complete output was

```text
'D05.Wilson.directional_isometry' depends on axioms: [propext, Quot.sound]
'D05.Wilson.four_isometries' depends on axioms: [propext, Quot.sound]
'D05.Wilson.wilson_operator' depends on axioms: [propext, Quot.sound]
'D05.Wilson.cleared_source' depends on axioms: [propext]
'D05.Wilson.mass_coefficient' depends on axioms: [propext, Quot.sound]
'D05.Wilson.wilson_minor' depends on axioms: [propext, Quot.sound]
```

| Artifact | SHA-256 |
|---|---|
| `WilsonDiscrepancy.lean` | `9ff226adfd95021771ec935efa8ae3277594c53d6cabc44ccb779e8f98093798` |
| Local compiled `WilsonDiscrepancy.olean` | `de4ec33339f376c55e3f54d58214e661ab102d8023dc8b21b2228678404ec053` |
| Upstream `lean-4.19.0-linux.tar.zst` | `6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe` |
