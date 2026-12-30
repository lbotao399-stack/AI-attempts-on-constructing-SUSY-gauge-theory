# Reproduction and internal checks

Local branch `issue1655/low-rank-pressure` was created from
`2132234d97c878a75827fbc268fe8642d228f42d`, tree
`967f700802ecee881992ac170871f40dbf43e6eb`. The delivery's external
revision.json records the final commit and trees without a self-reference.
Renko6626 is the human operator. OpenAI Codex performed the work on
29 December 2026 UTC. The requested configuration was GPT-6.3-Astra.
The runtime variant is not independently exposed here. Only this
standalone lane is changed. No hosted publication or ownership change.

## Commands

From this directory with the official Linux Lean 4.19.0 distribution
on PATH, Python 3.12.14 and SymPy 1.14.0, the offline command is

```sh
python3 -I -B -W error replay.py
```

[Standalone output](replay419.log) and [source verification output](source419.log)
are captured separately. The extra source mode was run as follows.

```sh
export PATH=/tmp/lean-4.19.0-linux/bin:$PATH
python3 -I -B -W error replay.py --sources /workspace/low-rank /tmp/flatdon /tmp/pfsource.zip /tmp/lowsource.zip
```

Replace the four paths by the repository with the named historical
objects, a read-only November donor clone, and the prior P and L ZIPs.
No network is needed. The source verifier checks the supplied Git trees
and blobs, uses the exact #907 input map, verifies both ZIP hashes
before opening them and unbundles their incremental Git objects only
in a new temporary bare repository. It checks the donor toolchain
4.32.0 and Mathlib pin `81a5d257c8e410db227a6665ed08f64fea08e997`.
This is a source check. The proofs in this lane use only Std from
Lean 4.19.0 commit `6caaee842e9495688c1567e78c0e68dbb96942aa`.
The November tree and the frozen overlay were inspected separately.
No November sources or binary objects are shipped.

The prior packets were decoded from the Library text transfers.

| Packet | SHA-256 of ZIP |
|---|---|
| P | `ba81f9980e1c22fcfdd7ca7e8575d2dc829b3174a9fa7dddcba015071a8ba1bd` |
| L | `9c93d40a8f6efcad6833cd23cb1624f692fb4d115cddaf6405d76c39f9df1019` |

Independent input replays from the pinned checkout and the extracted
packet directories also passed. The following are the commands, with
the working directories used here.

```sh
cd /workspace/low-rank/n1/research/overlap_d11_nonexact_center_flux_20261226
python3 -I -B replay.py
cd ../overlap_adjoint_20261205
for t in check_overlap_folded_dec24.py check_overlap_folded_transport_dec24.py check_overlap_path_form_dec20.py check_overlap_path_floor_dec20.py check_overlap_path_frames_dec20.py
do
    python3 -I -B -W error "$t"
done
cd /tmp/lowsource/n1/research/overlap_formal_center_sector_20261230/low_list
python3 -I -B replay.py
cd /tmp/pfsource/n1/research/overlap_formal_center_sector_20261230/pfaffian
python3 -I -B replay.py
```

F verified 47 historical blobs, its Lean and symbolic tests and three
pinned prior scripts. The five A scripts reported 77,713, 14,023,
11,268, 18,471 and 285,008 finite checks respectively. P and L each
completed their standalone replays.

## Local finite proofs

Replay invokes the following commands with a fresh temporary directory.

```sh
export LEAN_PATH="$(mktemp -d)"
lean -DwarningAsError=true -o "$LEAN_PATH/Pressure.olean" Pressure.lean
lean -DwarningAsError=true Audit.lean
python3 -I -B -W error check_depth.py
python3 -I -B -W error check_counts.py
python3 -I -B -W error check_minor.py
```

* All 11 theorem reports in [the audit](axioms419.txt) match byte for
  byte. Their union contains only `propext` and `Quot.sound`. No
  proof holes, new axioms, native decisions or local unsafe code.
* [The Lean module](Pressure.lean) takes pairs of integer heights
  and thresholds. For the paper bridge replace each nonnegative
  scalar by the floor of $D$ times its square with **one** common
  $D$. Ties and weak order are preserved, and every strict comparison
  stabilizes for a given finite list. In the homogeneous inequalities
  divide out the common power of $D$, take $D$ to infinity and take
  nonnegative square roots. For deletion the prefix has length $r$
  and the suffix count is $(n(w')-r)_+$ by sorting. For shell take
  prefix length $k$, lower and upper bounds $T_{k+1},T_k$ on the
  crossing event (at zero take both $T_1$). For split_exact choose an
  intersection point as in ranks §4. These limit, ordering and
  spectral arguments are mathematical steps outside Lean.
* [Exact outputs](exact.json) are compared to deterministic single-line
  JSON byte streams. check_depth uses rational exponents on all
  12,001 prefixes. check_counts checks 3,431 sorted squared spectra,
  1,155 with ties, 24,452 cuts, 3,003 with surplus zeros, and 50
  weighted fixtures of both parities, including the piecewise derivative
  of the constant-floor pressure. check_minor checks the signed
  determinant coefficient, rank deficiency and misalignment. It
  includes a synthetic paired sign rotation and a single genuine
  four-AP $N=2$ magnetic mode with $det K=1/3+sqrt3/6$.
  The fixtures do not evaluate the gauge integral or certify
  asymptotic estimates.

## Separate review

Internal Codex reviews were performed on the arguments and source
interfaces. They give no external referee or maintainer approval.

* The matrix-test contributor reviewed pressure and depth, which
  were written separately. The review checked the complex disk,
  determinant normalization, mass and parity cases, redraw measure,
  prefix exponents, the locality and divergence bounds against the
  pinned source, and found no blocking error. It led to the explicit
  all-mass citation for (P4) and a clarification on sheet estimates.
* The depth contributor reviewed pressure, ranks, the Lean bridge and
  counts independently of the pressure author. The review checked the
  operator gap, complex trace estimate, fixed minor, gauge pushforward,
  R9 endpoint, count replay and Lean audit. The fixed physical tag
  budget and the integer-to-real bridge are explicit above and in README.
* A third contributor to the spectral estimates performed an additional
  cross-check of the laws and rank arguments, including independent
  rational tests of both record-rank tails and the restored-pair identity.
  This check overlaps the derivation and is not an independent review
  of every claimed result.

The final cross-read versions of the mathematical notes have SHA-256

```text
2816937655af3509c22d4577fcb5e1f743afa275191e3fe082cb1a59f136b0a6  depth.md
a797da068b5c7ae1cd05115c4a7b327c89b24d5754ae1bbe56bb73c0bf2b7109  pressure.md
e2f6d6ddc467fe51046d02849afb146d2f766cd45683b1d01ba7686cd0190fae  ranks.md
2759010410d5b0eab947f6569b64b9a067ab4d77c9e34f8851cc026739b79738  Pressure.lean
```

The new pressure estimate depends on the cited paper proofs, including
the index, smooth references, thermal flow and signed operator bounds.
No completion credit is requested. See the README for unresolved
estimates and the exact external-sector limitations.
