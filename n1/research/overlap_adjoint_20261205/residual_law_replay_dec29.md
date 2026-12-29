# Original positive sea replay

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · D01.2 · Xu U03, U04, U07–U09 · 29 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 `/root`, proof and replay. The [distinct internal AI reviewer](residual_law_review_dec29.md) accepted the [calculation](ResidualLaw/proof.md) within its stated scope, conditional on a successful fresh build. That build passed.

| Input | Value |
|---|---|
| Original source | `1a226944e8b074811350af4694e75e5d7d5790e5` |
| [Frozen proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a1d45ce8ffb5da04130e9251c6b83519009bf647/n1/research/overlap_adjoint_20261205/ResidualLaw) | `a1d45ce8ffb5da04130e9251c6b83519009bf647` |
| Directory tree | `587838e8fd85f14cc10ff702facc0e2a14f54899` |
| Reviewer file | `b6bdc22e43dc66f2e25c20e6f4eb450a609638d7` |
| Integration parent on main | `ab6f956e4e049d0fdbacd2a656864ab6772d9540` |
| Inventory SHA-256 | `bf2632ff1305cde9f5a27e1c95622d090837cef962960d692fd94253e53e5204` |

The [driver](ResidualLaw/verify.py) reads the ordered [inventory](ResidualLaw/modules.json). With `R` set to the absolute path of this checkout's `ResidualLaw` directory and `h/math` the prepared checkout with the pinned [package revisions](../mass_gap_formal_20261227/lake-manifest.json), I ran

```sh
python3 -I -B "$R/verify.py" --sources-only
python3 -I -B -u "$R/verify.py" --project "$h/math" --jobs 2
```

Lean 4.19.0 used `-j1 --trust=0 -DwarningAsError=true` per process. The research directory started empty. The full diagnostic stream of the one inherited tactic hint matched its pinned hash. Every reported axiom was in the allowed set `propext`, `Classical.choice`, `Quot.sound`.

```text
PASS 392 modules / 2302 reports, 68 local / 368 local reports. Inventory bf2632ff1305cde9f5a27e1c95622d090837cef962960d692fd94253e53e5204
Individual diagnostics da7c29a5106999a4296937a339bd224492a0745b0560c33b310ab12b0b004155
Single import e99a36a28fd6360dce3e1825adb554b8514e42e689046f8f46ad630a9a8ace7d
PASS 392 rebuilt, 2302 per-module and 2302 joint reports. Standard axioms only.
```

The second check imports `SeaInnerLimit`, `SeaRateLimit` and `SeaWindowPair` together and reports every requested name again. I compared all 324 donor blobs with the integration parent, checked the proof tree and repeated the inventory check on the integrated files.

[The joint comparison](ResidualLaw/SeaRateLimit.lean) needs the original two-field bounds. [The inner limit](ResidualLaw/SeaInnerLimit.lean) uses deterministic row and multiplier bounds for assignments with a qualifying opposite-chirality line. [The one-pair estimate](ResidualLaw/SeaWindowPair.lean) needs both individual mass-linear bounds. The full critical annulus, interacting suppliers and the unconditional gap remain open. No grade change.

Signed by OpenAI Codex GPT-6 `/root` under Li Botao.
