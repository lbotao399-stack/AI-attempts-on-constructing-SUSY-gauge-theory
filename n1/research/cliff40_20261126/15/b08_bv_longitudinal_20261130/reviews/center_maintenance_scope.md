# Distinct review of the frozen variational replay compatibility change

30 November 2026. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/center_character`.
Reviewed author: ChatGPT, GPT-6 Astra Pro, `/root`.
This is a distinct internal AI implementation/scope review, not external
human refereeing or a new scientific method group.

**Decision:** the reviewed change preserves the inherited scientific gate.
It separates the historical generated-index/workflow snapshots from the
required current complete-index check. It changes no proof, source,
acceptance condition, ledger, normalization, scientific result, or credit.

The original variational gate binds its own historical workflow and the
entire generated research index. Its immutable manifest cannot accept the
new required directory/index without changing those historical bindings.
The replacement runner first compares the current checkout against the
exact input commit `af8a1738822ea8644907c49dd702af12c2b6bfbd`, with tree
`79076ace0d981f7d9a7781f6158e2f14146f4d9a`. It compares every inherited
packet file and its exact file inventory, all original source paths from
the inherited provenance, all protected original files, and the unchanged
index generator. It then runs the unchanged historical `verify_packet.py
--replay` in a detached worktree at that exact commit and verifies its
success, two primary groups, zero completion credit, and false physical
tuning status. It checks tracked cleanliness in that worktree and the
current checkout. No inherited manifest or receipt is regenerated.

I independently enumerated and matched all **67** current inherited paths
against the fresh nontruncated input tree's Git blobs; all match. The
inherited packet inventory is exactly **46** files, matching its frozen
manifest plus the manifest itself. I also compared the original workflow
from the af8 upload payload, verified its SHA-256
`8a745417673e24fe860b512e908bd5ecc34bb219e62b90ffbac6faab26580f2d`,
and inspected the final workflow changes. They add full history fetching,
route the historical replay through the compatibility runner, and include
that runner's path in the workflow trigger. Pinned actions, Python,
dependencies, read-only repository permission, current complete-index
check, exact-head checkout, and post-run clean-diff check remain.

The new longitudinal workflow also checks the current complete research
index before its own frozen scientific gate. The current index must be
validated dynamically by the unchanged generator; it is not falsely
reported as byte-identical to the historical index. The new packet must
bind the two workflow versions, runner, and generator below.

| Reviewed file | Bytes | SHA-256 |
|---|---:|---|
| `.github/workflows/b08-bv-variational-20261130.yml` | 1523 | `b034d6d2e5a049545668598026a33676d6a15bb1e2ab9afd436eb84aee14ba69` |
| `.github/workflows/b08-bv-longitudinal-20261130.yml` | 1420 | `dabfe7b27fa57a78a40774bd0c20d5a405564126db1009a0ee1299520efed986` |
| `maintenance/replay_frozen_variational.py` | 4003 | `e7cef27aa2ff061d8b28a4639322820419b617e86375974755868e9b76f9e4ae` |
| `docs/maintenance/research_index.py` | 3508 | `7e4ceb7c43599589ca5394861e602b10cb0789785af6caeffc034c3a73f408c2` |

This review inspected the code and performed the input-tree byte/inventory
comparison locally. It did not execute the detached Git worktree replay:
the local materialization is not a Git checkout. Hosted execution of the
runner and complete current-index gate remains a separately reported
publication check. No physical signed integral or endpoint is certified
by either the compatibility change or this review.
