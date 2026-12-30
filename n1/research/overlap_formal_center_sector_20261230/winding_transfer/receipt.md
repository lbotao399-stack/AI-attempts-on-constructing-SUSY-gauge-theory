# Source interface and verification receipt

Local branch `work/1655-overlap-formal-center-sector-winding-transfer`
starts at `2132234d97c878a75827fbc268fe8642d228f42d`,
tree `967f700802ecee881992ac170871f40dbf43e6eb`. The ZIP manifest
names the result commit, repository and lane trees and every blob.
Issue 1655, route `adjoint_overlap`, operator Renko6626.
OpenAI Codex, GPT-6 family. The requested GPT-6.3-Astra build
and effort were not independently observable. All internal reviewers
used the inherited model. This is a standalone supplier with
no change of ownership, ledger, grades or shared source.

The route and issue reads (#1655, #907, #1639, #914, #936
and the [final #1628 clarification](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1628#issuecomment-8190664690))
and the original formal adapter inspection carry forward from
the three read-only packets below. This wave rechecked their
objects and the original histories. The #1628 D01 scope receipt
pinned here concerns $m=a\rho_{\rm sea}>0$ and the corresponding
mass-dependent numerical subtraction. It supplies no estimate
used here. This packet neither uses nor modifies the maintainer's
port checkout. No source from the upstream distributions is packaged.

## Source and declaration interfaces

The repository and Git blobs are in [pins.json](pins.json).

| Input | Revision | Role |
| --- | --- | --- |
| #907 historical | `2ceab7367bc3dd79ec7c26d7ad9fa9b5a3629250` | F original 47-blob manifest |
| #914 primary | `67aea1b299a523e7915c2d114ba5f2188f0dc623` | five unchanged blobs |
| #914 ready | `3bf0f32190306a4e27fc1fea2c0d90853a5b9426` | eight unchanged blobs |
| #936 merge | `c26ffd1ab7b04d2df1a0c359c62a289902d50b93` | nine unchanged blobs |
| P / pfaffian | `b052ad2d600422a39d28ff89a068b74c13c8c0de` | orientation and port adapter |
| low_list | `74586ba7cadf0ff1af43efab241b58d87b858a72` | words.md, R8 target |
| W / positive_words | `8c24cb1ead6a933d3448a19077527f4b9e2f6d6b` | transfer.md §§1–4, H1 only |
| #1639 | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | pinned port overlays and build pin |
| chiral donor | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | lattice, operator and Fock declarations |
| N / November informal | `6ca21d98b4022263fd7f2a3de5b5913b8495ee02` | `continuum-yang-mills-theory.pdf`, printed page references |

The N PDF has Git blob `693327be07b624cd7c98344da10f6c6bab533fbb`
and SHA-256 `1b010c933d7fa42ac693b6f3fba27ff1a7b9e32564d811ba5f66e10c814fac24`.
Use in particular pp. 42, 44, 110–138, 140–160, 177–193,
943–945 and A/overlap_spin_gaussian_dec25.md. The original
November review at `n1/research/overlap_november_step_review_20261229/README.md`
is also pinned. This is an analytic comparison with the referenced
arguments, without importing them as Lean axioms.

Use P/bridge §§1–2 to identify `SU.matter` and `SU.Pair.pairing` in
the two `formal/overlay/YM/CF/Matter` files. The basis map takes
$X_j=-i\sigma_j/\sqrt2$ to the symmetric square coordinates of
$X_j i\sigma_2$. It intertwines the real adjoint and has determinant
$-1$ per spin and site, hence $+1$ overall. Transport a test row by
the adjoint of the basis map, and the skew bilinear form by transpose.
Use `Lat.frame`, `Lat.Tx`, `WilsonFrame.H0`, `WilsonFrame.H`,
`spinJ` and `WilsonFrame.overlap` of
`YM/CF/Lattice/{Frame,Cliff,Overlap}.lean` and
`YM/CF/Operator/Gap.lean` on all signed columns. Keep
`Fock.pf`, `Fock.paired_vac` and `Fock.pf_spread` from
`YM/CF/Fock/{Coord,Pairs,Laplace}.lean` with the original positive
exponent and original word order. None of these declarations is
replaced by a Grassmann integral divided fieldwise by its vacuum.
The new proof files concern geometric and arithmetic data extracted
*after* forming the tested coefficients. They do not compile or
formalize that analytic adapter.

* For `FlagHalo.Packing` use only selected labels, `hit` their
  actual support, `assigned` the retained $J$, `D` actual or listed
  flags and `near` distance at most $4R$. The cover and disjoint
  fields are the packing identity. The halo field is proved for
  the generated labels in repair.md. `oneOwner`, `refined` and
  `allReads` give recovery of an entire stricter cluster and
  its queries by one selected label. `merge` covers grouping whole
  labels by the final merged owner. New tests on enlarged unions
  are retained separately. `frameChange` proves the central
  sign cancellation after tree normalization.
* For `WindingCover` and `WindingRoot` take $D=32$, $h=1$
  (this $h$ counts boxes per payment), $B=2$, $b=b_s$ and
  the stored support projected to one witnessing coordinate.
  The allowance for a record is its majorant at exponent four,
  its cost uses exponent one. Use [mapping](mapping.md) for
  the two witnesses and general block size. For (9) normalize
  each error by $w_s$ and use $w_{s+1}\le w_s$. The terminal
  startup may be an extra step with zero incoming error, or
  use `WindingTail.transfer` with its nonzero terminal bound.
  A real $K_L$ can be rounded up before the side margin is set.
  Lean checks finite lists and integer costs including rational
  costs by common scaling. The real inequalities, infinite absolutely
  summable sums, and the analytic justification of the record
  assumptions are separate paper steps.

## Reproduction

The main compatibility pin is Lean 4.19.0. The port pins Lean
4.32.0 and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.
Only Std and the local files are used, with no Mathlib resolution
or dependency override. [4.19 log](replay-4.19.0.txt) and
[4.32 log](replay-4.32.0.txt) record the exact Lean Git revisions.
From this directory the full verification commands used were

```sh
set -e
set -o pipefail
for v in 4.19.0 4.32.0; do
  PATH="/tmp/pf-build/lean-$v-linux/bin:$PATH" python3 -I -B replay.py \
    --repository /workspace/wt-1655 --first /workspace/pf-1655 \
    --second /workspace/low-1655 --third /workspace/pw-1655 \
    --port /workspace/wt-1655 --donor /tmp/pf-up \
    --manuscript /tmp/wt-donor/theory.pdf | tee "replay-$v.txt"
done
```

The checkout flags are independent and optional for the offline
finite tests. Point each at a Git object store containing the
specified revisions. `--manuscript` verifies the exact PDF bytes.
`replay.py` uses a fresh temporary `LEAN_PATH` for local imports,
runs `lean -o` on Tail, Cover, Connected, Root and Ownership and
`lean Audit.lean`. Both versions give the identical [45-name
audit](axioms.txt) covering every public declaration and the four
named fixture theorems. The only dependencies reported are
`propext`, `Classical.choice` and `Quot.sound`. No proof holes,
new axioms, native decision procedure or unsafe definitions are used.

`check_frames.py` performs 458,752 exact quaternion checks on the
28 classes, detecting nonconstant central discrepancies for direct
sheet replacement in all 28 and verifying the ordered-net witness.
`check_windows.py` checks 36,432 refined ownership cases, 180 scale
steps, all nested mask statuses symbolically, and window and inverse
identities over exact rational matrices of dimensions 7, 8 and 10.
These include negative controls for dropping crossing rows, replacing
a window by a global inverse, exchanging inverse order, deleting mask
corrections and ignoring the halo. They are finite diagnostics only.

## Independent internal review and limits

Three separate internal agents challenged parts of the proof and
cross-read one another's contributions. Their findings led to the
following checks in the present text.

* `spectrum` checked the repair on terms with deleted defaults,
  the $300b$ compulsory tests, $10b$ frozen reads, $500b$ ownership
  and separate $600b$ and $620b$ guards. The final review of
  comparison.md found no residual failure of the signed mask or
  fixed-input Lipschitz estimates under the listed assumptions.
* `degree_review` checked the pressure signs, full versus marginal
  inverses, charges and long gauge tails. The original draft
  blurred a graph-zero scalar with the true twisted flat stationary
  evaluation. The latter can contain a full-period curvature.
  It is now a genuine long term, including in the weak-box estimate.
  The revised absolute argument passed that targeted check.
* `lean_setup` checked the preservation of support at the numerical
  completion, reset, and forced merger stages and the geometric
  constants. The count uses stored centers for final flag queries.
  The wave is the four-AP reading. The scale recursion permits the
  nonzero startup cost.

There was no proof of pointwise vertex-sign equivariance for an
arbitrary frozen net. A counterexample and a replacement on B
alone appear in repair.md. No proof has been obtained outside
the pre-summation assumptions and geometric range in README.md.
These reviews are internal checks, not an upstream scope assessment.
H2 and the full external-sector claim remain open.
