# Pins, commands and scope of verification

This lane uses the exact [main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d), [PR head](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5) and [November chiral donor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0). The [verified input manifest](pins.json) and [assembled project manifest](port-pins.json) include 59 original blobs, 27 assembled modules, package revisions and both compiler archives. All external source is read locally. Nothing here redistributes donor text.

| Tree | Git object |
|---|---|
| Main | `967f700802ecee881992ac170871f40dbf43e6eb` |
| Frozen port | `e8df6fc3b0e18f4d3445a6c61b0649a72366b286` |
| Frozen `formal/` subtree | `d7234c93ce511c2a3f3563679b4645db3e9b932a` |
| Assembled project, excluding `.lake` | `c7e69ac4ebaedb01cbee8e89bdcf4886e12ee671` |
| Donor | `91795db484ac3175bc4de69403ee9ddd356db381` |
| Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` | `5ea66b811b8461daae82f14d356fed2a287d7c40` |

## Local preparation

The issue and PR scope were checked through the GitHub connector, including #1655, #907, #1639 and #268. The main checkout was already present. The following operations were run on it. The local branch `work` prevented a nested `work/…` ref, so the branch uses another name. All tracked changes are confined to the one lane.

```sh
git fetch --no-tags origin main f16318c1a7f9c442db24e901d70bd5e6a54a14a5:refs/scratch/topology-port
git switch -c local-1655-topology 2132234d97c878a75827fbc268fe8642d228f42d
```

The bootstrap agent worked in `/tmp/ftboot`. In a fresh directory use the following commands with `REPO` set to the original repository. The agent used the same assembly command with a local `formal/` archive and checked the donor HEAD and tracked cleanliness.

```sh
git init -q donor
git -C donor fetch -q --depth 1 https://github.com/yang-mills-group/OpenAI-chiral-20261115.git 986dd35e0c0c930b90b0cd5886fb066ff7126be0
git -C donor checkout -q --detach FETCH_HEAD
git -C "$REPO" archive f16318c1a7f9c442db24e901d70bd5e6a54a14a5 formal | tar -xf -
python3 -I formal/port.py assemble donor project
curl -fLsS --retry 3 -o lean.tar.zst https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst
tar --zstd -xf lean.tar.zst
curl -fLsS --retry 3 -o lean32.tar.zst https://github.com/leanprover/lean4/releases/download/v4.32.0/lean-4.32.0-linux.tar.zst
tar --zstd -xf lean32.tar.zst
```

## Completed runs

The [log](replay.txt) is the actual stdout of this command from the lane directory. The Lean driver creates a temporary project per compiler, builds the pinned main `Flux.lean`, then `Cubical`, `Flat`, `Classes`, `Transport` and `Operator`. It generates and compiles `Audit.lean` with one `#print axioms` per theorem, checks the whitelist and records the groups. Lean 4.32 has a new unused-simp-argument linter for tactics needed by 4.19. The dual replay suppresses this linter only for 4.32. No proof check is disabled.

```sh
python3 -I -B -u replay.py --repo ../../../.. --donor /tmp/ftboot/donor --project /tmp/ftboot/project --lean /tmp/ftboot/lean-4.19.0-linux/bin/lean --lean /tmp/ftboot/lean-4.32.0-linux/bin/lean
```

`--repo` checks both original Git revisions, `--donor` checks the donor blobs, and `--project` checks the assembled paths and extracts the exact pinned color polynomials locally for comparison. No path is needed in addition to the main repository for a default Lean 4.19 replay without the port checks. Without Git objects use the original D11 dependency as `--flux FILE`. Its SHA-256 is `cdc1c7ceb38cfebc518cbc2b9bdf8a21beff3331ebf46c39861406cc6ba4e678`. Omit `--repo` in that mode. The exact Python calls in the full replay are

```sh
python3 -I -B diagnostics.py
python3 -I -B basis.py /tmp/ftboot/project
python3 -I -B perturb.py
python3 -I -B hessian.py
```

The first Lean drafts needed explicit finite-site decidable equality, Boolean cancellation lemmas and a rewrite restricted to the intended occurrence. The Schur calculation required polynomial expansion before testing equality. The successful final replay includes all corrections. No floating-point spectral or sampling assumption is used in these checks.

## Separate Mathlib client

The **actual port** pins `leanprover/lean4:v4.32.0`. Changing its dependency graph to Lean 4.19 would not test this pin. The standalone modules have no Mathlib import and were checked on both compilers. The port's nine git dependencies were fetched at their manifest revisions using shallow local checkouts and verified without changing the manifest. The precompiled Mathlib cache returned HTTP 403 at the network CONNECT step, including a read-only retry. The fallback `lake build YM.CF.Matter.Rep YM.CF.Lattice.Overlap` started successfully but did not complete the approximately 3,000-module closure during the supplier run. No build success of the full port or of `PortClient.lean.in` is claimed. No alternate library revision was used. The [build checkpoint](port-build.txt) records the exact cache command, the isolated tree calculation and the point at which the fallback stopped after 860 successful build lines. The separate smoke file mentioned there was local to the bootstrap experiment. The candidate below is the supplied interface.

For an optional independent client check in a disposable assembly with the same manifest, use the **additional** `YM.CF.Matter.Mass` import and the following commands. These are a replay recipe, not a claimed successful run. The client can be kept outside the project tree.

```sh
export PATH="/tmp/ftboot/lean-4.32.0-linux/bin:$PATH"
cp PortClient.lean.in /tmp/ftboot/PortClient.lean
cd /tmp/ftboot/project
lake build YM.CF.Matter.Mass YM.CF.Lattice.Overlap
lake env lean ../PortClient.lean
```

Formal integration would also require discharging the actual combined physical conventions, downstream bias replacement and all remaining full construction hypotheses. Any edit to the maintainer's port requires separate coordination.
