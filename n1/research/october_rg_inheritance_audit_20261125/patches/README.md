# Prepared correction for PR #53's displayed Wilson coefficient

25 November 2026. Issue #110, task `october-rg-inheritance-audit`.
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`upstream_audit` agent.

[pr53_beta_normalization.patch](pr53_beta_normalization.patch) is a minimal
unified diff against PR #53's `reconstruction.md` at commit
`124467b82fc5ba98dd409255d531951a3e848a69`. Its exact input blob is
`04db2729ce6319e59844a7b451d92ffcefc24cb5`.

The patch replaces the unexplained `beta_lgt = beta/2` statement with
`beta = 4/g_a^2` and adds one sentence specifying that this is the
coefficient of the displayed plaquette energy `E(U)`. The input note does
not separately define `beta_lgt`; the correction therefore addresses
that displayed Wilson coefficient, without assigning a convention to
any other symbol. All other claims and later calculations are preserved.

The canonical [Wilson action, equation (1)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/82be13a88f2fc0b8f30fa39f2201da0fc538b63f/n1/research/stage30_20261124/wilson/ward/compact_one_loop.md)
gives `S_W = 4E`. Consequently the literal gauge action `S_W/g_a^2`
has coefficient `4/g_a^2` in front of that same `E`. Upstream
[`YangMills.energy_eq`, `YangMills.law_eq`, and `wilsonFamily`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/WilsonBridge.lean)
preserve `beta` between the public and internal laws. The fuller source
check is in [source_contracts.md](../source_contracts.md).

## Validation and application

The patch was checked and applied only in an isolated temporary Git
tree containing the exact original file. `git apply --check`, the actual
`git apply`, and `git diff --check` all exited zero. The complete result
was compared byte for byte with the expected two replacements; reversing
those replacements recovers the complete original. The result changes
one file, adding three lines and removing one. No original PR #53 file
or GitHub branch was changed.

[pr53_beta_normalization_check.json](pr53_beta_normalization_check.json)
records the original blob and SHA-256, patch SHA-256, resulting blob and
SHA-256, commands, and assertions.

For a checkout containing the pinned original file, from its repository
root, the prepared patch can be checked and applied as follows:

```sh
git apply --check /absolute/path/to/pr53_beta_normalization.patch
git apply /absolute/path/to/pr53_beta_normalization.patch
```

A later PR #53 revision should be checked again before application. This
patch changes documentation only and requests no milestone or score change.
