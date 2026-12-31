# Step 5 Exact Part (`TargetReconstruction.AuxiliaryPositive`) — Complete Status

**Result**: **FULL `TargetReconstruction.AuxiliaryPositive` CLOSED & KERNEL-VERIFIED (`leanchecker -v --fresh Check174` exit code 0)!**

- **Date**: 2026-12-31
- **Compute node**: `pro5kvrdma3` (Lean 4.32.0, `CUDA_VISIBLE_DEVICES=""`, `nice -n 10`, `--trust=0`, `-DwarningAsError=true`)
- **Upstream target**: PR `#2440` (`origin/work/tame-integrand-20261231`, `TargetReconstruction/Statements/AuxiliarySplit.lean` & `TargetReconstruction/Auxiliary/{Integrand,Split}.lean`, unmodified, SHA-256 verified byte-identical)
- **Local synced directory**: `remote-runs/astra-side-1229-2203/priority/target150/src174/TargetAuxiliaryPositive/`
- **Remote build directory**: `pro5kvrdma3:/data/guoshaoyang/susy-lean-verify-xu21-20261228-0151/target150/work174_auxpos/`

---

## 8-Clause Status Table (`Statements/AuxiliarySplit.lean`) + Full Composition

| Clause | Node | Status | Exact File & Theorem | Blocker / Next Lemma |
|---|---|---|---|---|
| **HeatFlow** | (G1) | **PROVED** | `TargetAuxiliaryPositive/HeatFlow.lean` — `TargetAuxiliaryPositive.heatFlow_proved` | None |
| **FlowGram** | (G3) (+ G2 `MatrixFlow`) | **PROVED** | `TargetAuxiliaryPositive/FlowGram.lean` — `TargetAuxiliaryPositive.flowGram_proved` (`TargetAuxiliaryPositive.matrixFlow_proved`) | None |
| **Symmetries** | (L1) | **PROVED** | `TargetAuxiliaryPositive/SymmetriesSeam.lean` — `TargetAuxiliaryPositive.symmetries_proved` | None |
| **SeamMove** | (L2) | **PROVED** | `TargetAuxiliaryPositive/SymmetriesSeam.lean` — `TargetAuxiliaryPositive.seamMove_proved` | None |
| **HeatSplit** | (L3) | **PROVED** | `TargetAuxiliaryPositive/HeatSplit.lean` (core in `HeatSplitCore.lean`) — `TargetAuxiliaryPositive.heatSplit_proved` | None |
| **MassGram** | (L4) | **PROVED** | `TargetAuxiliaryPositive/MassBerezinGram.lean` — `TargetAuxiliaryPositive.massGram_proved` | None |
| **BerezinGram** | (L5) | **PROVED** | `TargetAuxiliaryPositive/MassBerezinGram.lean` — `TargetAuxiliaryPositive.berezinGram_proved` | None |
| **HaarGram** | (L6) | **PROVED** | `TargetAuxiliaryPositive/HaarGram.lean` — `TargetAuxiliaryPositive.haarGram_proved` | None |
| *TameIntegrand* | *(L7, upstream PR `#2440`)* | **PROVED (upstream)** | `TargetReconstruction/Auxiliary/Integrand.lean` — `TargetReconstruction.Step05.tameIntegrand` | None (not duplicated) |
| **Fibre** | Composition | **PROVED** | `TargetAuxiliaryPositive/AuxiliaryPositive.lean` — `TargetAuxiliaryPositive.fibre_proved` | None |
| **AuxiliaryPositive** | **Full Step 5 Target** | **PROVED** | `TargetAuxiliaryPositive/AuxiliaryPositive.lean` — `TargetAuxiliaryPositive.auxiliaryPositive_proved` | **NONE — FULL TARGET CLOSED** |

---

## Verification Summary

### 1. Build & Compiler Guardrails
- Built all 95 modules via `python3 build174.py` on `pro5kvrdma3` with `CUDA_VISIBLE_DEVICES=""`, `nice -n 10`, `--trust=0`, and `-DwarningAsError=true` on all `TargetAuxiliaryPositive.*` modules and `Check174`.
- **Forbidden-token audit** across all 13 `TargetAuxiliaryPositive/*.lean` files (`sorry`, `admit`, `axiom`, `unsafe`, `opaque`, `partial`, `native_decide`, `sorryAx`): **0 matches (`CLEAN`)**.

### 2. Exact Type Check & `#print axioms` (`Check174.lean`)
Every proved theorem is checked verbatim with `example : <ExactUpstreamType> := <proof>` in `Check174.lean` (`TargetAuxiliaryPositive/Check174.lean` and top-level `work174_auxpos/Check174.lean`):

```text
'TargetAuxiliaryPositive.heatFlow_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'TargetAuxiliaryPositive.matrixFlow_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'TargetAuxiliaryPositive.flowGram_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'TargetAuxiliaryPositive.symmetries_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'TargetAuxiliaryPositive.seamMove_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'TargetAuxiliaryPositive.heatSplit_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'TargetAuxiliaryPositive.massGram_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'TargetAuxiliaryPositive.berezinGram_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'TargetAuxiliaryPositive.haarGram_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'TargetAuxiliaryPositive.fibre_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'TargetAuxiliaryPositive.auxiliaryPositive_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3. Independent Kernel Replay (`leanchecker`)
- **Full fresh replay**: `leanchecker -v --fresh Check174` — **PASSED (exit code 0, `real 20m28.853s`, `user 20m25.092s`, `sys 0m3.679s`)**.
- **Per-module replay**: `leanchecker -v` passed (exit code 0) on all 13 `TargetAuxiliaryPositive.*` modules, `Check174`, and all 3 PR `#2440` modules (`TargetReconstruction.Statements.AuxiliarySplit`, `TargetReconstruction.Auxiliary.Integrand`, `TargetReconstruction.Auxiliary.Split`).

### 4. Upstream PR `#2440` Statement Integrity (SHA-256)
Verified byte-identical between `origin/work/tame-integrand-20261231` (`n1/research/target_reconstruction_20261230/`) and `pro5kvrdma3:$sx/work174_auxpos/`:

| Upstream File | SHA-256 |
|---|---|
| `TargetReconstruction/Statements/Auxiliary.lean` | `ae77e94bb767d81dd5d9852d1ec1e96967c77c409132f2f3430c5034325e4730` |
| `TargetReconstruction/Statements/AuxiliarySplit.lean` | `689a27b72bbafbd0ea465cd9d7037e3efedc654a2ed8d2b6bd033ae615a9ebae` |
| `TargetReconstruction/Auxiliary/Integrand.lean` | `1ddc6863b765adcf427cb26357c3343796ed6a83318b6dab44eea6d1b19ff204` |
| `TargetReconstruction/Auxiliary/Split.lean` | `c5df60bdfffa49dc81f027c193352aaa45116f76f960babbb2357c64adfc8324` |

### 5. Synced `TargetAuxiliaryPositive/` Module Inventory (Local ↔ Remote Byte-Identical SHA-256)

| File | Bytes | SHA-256 | Role |
|---|---:|---|---|
| `GrassmannDeriv.lean` | 29,918 | `351b285b6195df2d5c4d61dde3ef2922d1407462cdfd189a19063930368f26d1` | Grassmann derivation, parity, Gaussian derivative, `berezin_subst` |
| `SeamRetiming.lean` | 22,623 | `c972e43bbd6d4f6b84b0085081f3f0c1ac13ccf63a44a639050efb2a57c475e5` | `seamSignMat` retiming (`seam N` → `retimedCut P 3`), geometry dictionary |
| `IntegralPositivity.lean` | 29,154 | `95a93bf7537d976845fd08ffec4242179c55370196ced1eb0451fb899fd6c356` | Supporting integral positivity helpers (pre-existing) |
| `CarExp.lean` | 23,308 | `3c257d20d0171813785e9703515ca5fa83ade95ea746ab10a79aa19b6b6b6d19` | `cfc` calculus for `tanh(uH/2)`, `log(cosh(uH/2))`, derivatives |
| `SymmetriesSeam.lean` | 15,033 | `2a59ae18baca565b231a6a02d17703474338cfdeb34c21c4758c12da563fa7be` | `gaussianOn_mul`, `(L1) symmetries_proved`, `(L2) seamMove_proved` |
| `HaarGram.lean` | 18,273 | `2fb7db23473c31f0b911fcae5491d00fcb104469016fcfbccc3df2774cc8b534` | Product-measure Monte Carlo transfer, `(L6) haarGram_proved` |
| `HeatFlow.lean` | 30,445 | `d010ecc49cfcc3baf96e5b8eb667578245112fdf07c10ef1567e0f8fd482e702` | `leftDeriv_eq_grassDeriv`, `heat_gaussianOn`, `(G1) heatFlow_proved` |
| `MassBerezinGram.lean` | 65,174 | `fc46188fb06899d753311a37470904b80eb6d4909f2f3be57ff289fa4d2c0495` | Graded commutativity, `berezinOn` positivity, `(L4) massGram_proved`, `(L5) berezinGram_proved` |
| `FlowGram.lean` | 49,310 | `b7751c377b3a2ac247d469eae68e7178df85ab73dd1aab554c88489d88a21336` | Lindblad positivity `(G2) matrixFlow_proved`, Grassmann ODE transfer `(G3) flowGram_proved` |
| `HeatSplitCore.lean` | 99,109 | `75103a886187d93eaa4670dfd4b02d66a29351febd105d6f174320f25c5176f2` | Spin-4 identities, `mirrorMat`, `mirror_grassDeriv`, Master Lemmas A/B/C (`heat_bondMat_{mid,wrap}`) |
| `HeatSplit.lean` | 64,837 | `9aa46f4d0eacbcce786aa4ad6d21f048f0ede151cb7281931f0b2223353e25f7` | Retimed Wilson block & crossing factorization (`P ≥ 1`), `(L3) heatSplit_proved` |
| `AuxiliaryPositive.lean` | 1,221 | `7caaa671e3b97e5c14478f1af777be0e53e46c69c57d4105b6434143844125fe` | Wires all 8 clauses + `tameIntegrand` → `fibre_proved` & `auxiliaryPositive_proved` |
| `Check174.lean` | 1,445 | `ad613b02f60e1810a70ee5ae9d07a61a528af8dfd1cde9adb881c73fa625fdd3` | Exact-type `example` checks + `#print axioms` for all 11 theorems |
