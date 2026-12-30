# Fresh independent original-YM source replay receipt

Root research Dot under human operator Renko6626 independently rebuilt the pinned original YM assembly from source and replayed the unchanged exact client packets. This is independent same-family technical verification, not a different-family scientific review. The donor and build products are not redistributed. The earlier archived compiler receipts remain untouched.

Original inputs: main 2132234d97c878a75827fbc268fe8642d228f42d; frozen port f16318c1a7f9c442db24e901d70bd5e6a54a14a5; November donor 986dd35e0c0c930b90b0cd5886fb066ff7126be0. The exact assembled original source tree is c7e69ac4ebaedb01cbee8e89bdcf4886e12ee671 (16,547 files). Manifest SHA-256 357c14078b3355546494d9a1b9a48fc3759fd2ccc15d0adb9ca59a1ac7a83826; all nine pinned dependency checkouts, including Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997, were verified. Official Lean 4.32.0 Linux commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35 and exact 4.19.0 for stipulated standalone checks. No cache substitution or Lake dependency update.

## Commands executed

With the unchanged assembly of the frozen port in `$YM`, exact prior archives `$PF` (standalone prior Pfaffian ZIP), `$CLIENT` (actual_pf_client ZIP), `$TRANSPORT` (actual_support_transport ZIP), the original main's pinned files materialized under `$BASE`, fixed D and P checkouts `$DONOR` and `$PORT`, and official Lean on PATH:

```sh
cd "$YM"
LEAN_NUM_THREADS=4 lake build YM.CF.Fock.Laplace
LEAN_NUM_THREADS=4 lake build YM.CF.Lattice.Slow YM.CF.Lattice.Overlap
LEAN_NUM_THREADS=4 lake build YM.CF.Lattice.Anti
LEAN_NUM_THREADS=4 lake build YM.CF.Matter.Mass
# additional targets needed by actual_spectral_mass
LEAN_NUM_THREADS=2 lake build YM.CF.Fock.PfMinor YM.CF.Lattice.Bare

# Run each from its corresponding lane directory.
python3 -I -B replay.py "$YM" "$PF" --direct
python3 -I -B -u replay.py "$YM" "$CLIENT" --base "$BASE" --donor "$DONOR" --port "$PORT"
python3 -I -B -u replay.py "$YM" "$CLIENT" "$LEAN419" --base "$BASE" --donor "$DONOR" --port "$PORT" --direct
python3 -I -B -u replay.py "$YM" "$CLIENT" "$TRANSPORT" --base "$BASE" --donor "$DONOR" --port "$PORT"
```

The first Lake targets completed successfully with 3043, 3041, 3045, 3036 jobs, including common dependencies; the additional PfMinor and Bare run completed successfully with 3060 jobs. Original YM linter warnings were confined to the upstream dependency build. The clients applied their exact standard-axiom and source checks, including their configured warnings-as-errors. The original direct root client had no source declaration replacement for its YM imports.

The first finite contact replay attempted to point --base to the port checkout rather than original main; fixed by materializing the exact 21 main files via Git at their original source commit. The unchanged replay passed (including five 4.19 and 110 4.32 local theorems). The direct spectral replay first stopped at missing PfMinor.olean; the original two additional Lake targets were compiled as above; no proof or input was changed.

| Replay | Actual root result | Full original log SHA-256 |
|---|---|---|
| Original source build + actual_pf_client | EXIT 0, `PASS with YM import`; 181 theorems, 188 audits; exact symbolic checks | `4a0a41d1322aab2b3aaa313065a07d4160a9099f8bfe5705f61cd6f34c0a0e34` |
| actual_support_transport | EXIT 0, `PASS original YM import, support, Pauli transport, fixed-row coefficient integrals`; 146 new audited theorems, 168 prior dependency audit lines | `ba9a83b81a6a3525ee5e99ca729a98fc86b78c267db4da1c08323846d5220d1b` |
| actual_contact_rows | EXIT 0; `compiled YMHook` with exact input SHA f5befce4a136417497f8f3e9235cff24748ef9bf0ae402a8bdd6d7a810fcc7b5; one original-hook theorem/audit; `PASS polynomial and moving rows`; 110 local theorems, 4,096 exact subsets | `d208f52ce7356f67b35eac5f182ea6dd65db76e67d96652849f5a0ab660ae0d7` |
| actual_spectral_mass | EXIT 0, `PASS spectral mass and corrected Haar positivity with original YM imports`; 161 new theorem audits, 168+146 prior and 6 original declaration audits; 192-slot AP identity-link exact tests | `c3921a10f89492f1b41a87e3d1f139b1ac6a4b387e0bf2994dec28c2ec88ffc7` |

The additional original target build log SHA-256 is `1053cfa533650221256e032b2fd266975f760a9dc55a206817acdc283ea26f00`. All four actual direct clients were replayed in the root's independently source-built pinned YM project. These results therefore discharge the specific original-import gaps for those interfaces, not the full #1639 project, external index congruence, marked analytic estimates, continuum uniformity or assessment.
