# Verification receipt and source interface

Task `overlap-formal-center-sector-20261230`,
[Issue 1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· route `adjoint_overlap` · D11/A09, finite step 03.
The first missing estimate in this lane is the order-one
upper bound on $D(t)$ of PI/odds (O1) for the protected residual.
[README](README.md) states the exact progress and the open inputs.

Local branch `work/1655-overlap-formal-center-sector-conditional-excess-counts`
starts at main `2132234d97c878a75827fbc268fe8642d228f42d`,
tree `967f700802ecee881992ac170871f40dbf43e6eb`. All changes lie
under `n1/research/overlap_formal_center_sector_20261230/conditional_excess_counts`.
The outer `revision.json` records the resulting commit, full tree,
lane tree, changed blob IDs and included incremental bundle digest.
Human operator Renko6626. OpenAI Codex GPT-6 family with three
inherited-model workers. The requested GPT-6.3-Astra variant and
effort were not independently visible. 30 December 2026 UTC.

The live scopes of #1655, #907 and #1639 were checked again and
their bodies matched the prior read. We retain the pinned project
instructions, November priority, route, catalog, acceptance and
obstruction register. This is a standalone supplier. The shared
index, formal source, paper, scoring, issue and port state were
left unchanged. All previous packets remain read-only.

## Inputs

[The main research root](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research)
contains A and F of [README](README.md). [pins.json](pins.json)
contains the exact Git revisions, source trees and individual
blobs, as well as the ZIP hashes and toolchain IDs.

| Input | Revision | Interface |
| --- | --- | --- |
| F historical #907 | `2ceab7367bc3dd79ec7c26d7ad9fa9b5a3629250` | 47-blob input manifest |
| #914 primary | `67aea1b299a523e7915c2d114ba5f2188f0dc623` | five unchanged blobs |
| #914 ready | `3bf0f32190306a4e27fc1fea2c0d90853a5b9426` | eight unchanged blobs |
| #936 merge | `c26ffd1ab7b04d2df1a0c359c62a289902d50b93` | nine unchanged blobs |
| P, pfaffian | `b052ad2d600422a39d28ff89a068b74c13c8c0de` | bridge §§1–2, degree (3) |
| L, low_list | `74586ba7cadf0ff1af43efab241b58d87b858a72` | inherited source context |
| W, positive_words | `8c24cb1ead6a933d3448a19077527f4b9e2f6d6b` | inherited source context |
| R, low_rank_pressure | `757712ea760e6d794c32193f434b6d025916c9f9` | ranks (R9), pressure (P1) |
| Q, first_quartet_integral | `4f99f0a73f2802cf541fdeafbdfb56ce7f72b9bf` | block (B1)–(B3), (B12) |
| PI, protected_index_weight | `2e90ae4cc365489f5bd511cdacfdc84745e7ccce` | odds (O1), determinant, diffuse, boundary, repair and islands |
| Frozen #1639 | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | port overlay, paper and manifest |
| November chiral | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | Wilson, representation and Fock declarations |

PI's full and lane trees are
`90027f8ed635aee2121a022fefb2d4e768555321` and
`07a88b092ab9dbec8697c81a86a468dc2e9d7702`.
The exact PI input ZIP has SHA-256
`e81b3e5ac339d96eb1f08a6207c625ffdcbf54cb58d9aba348888f1afbabed18`.
I checked all 24 PI members against Git byte for byte. The full
replays below also verify 16 R, 20 Q and 24 PI members and their
three embedded bundle digests.

## How the calculation meets the source

In `formal/overlay/YM/CF/Matter` use `SU.matter` and
`SU.Pair.pairing` with P/bridge's unitary identifying the real
adjoint axes $X_j=-i\sigma_j/\sqrt2$ with symmetric coordinates
of $X_j i\sigma_2$, scaling the cross entry by $\sqrt2$.
Use unitary conjugation on transport, the adjoint on row
covectors and transpose on skew forms. This change has determinant
$-1$ per site and spin and $+1$ overall. In the assembled
`YM/CF/Lattice/{Frame,Cliff,Overlap}.lean` and
`YM/CF/Operator/Gap.lean` use `Lat.frame`, `Lat.Tx`,
`WilsonFrame.H0`, `WilsonFrame.H`, `WilsonFrame.gap`, `spinJ` and
`WilsonFrame.overlap`. Apply the four actual signed shifts first.
Take `Fock.pf`, `Fock.paired_vac` and `Fock.pf_spread`
in `YM/CF/Fock/{Coord,Pairs,Laplace}.lean` with the ordered
positive Berezin convention.

Q/block (B12) keeps the orientation of the original undivided
insertion $J_r=[u^r]\operatorname{Pf}(C(D+uI))$ with
$\Phi=(\nu^2-4h^2)/(4(r^2-h^2))$. On $|\nu|=2r$
the surviving product is $H_r$ at $s=r$, zero at $s>r$.
Only the selector is used here. There is no alteration of equation
contacts or ordinary coefficient signs. Apply (P1) on the opposite
chirality to the **full** linked operator. For the physical
width-three row, use A/uv20_exact_blocking 27–64 with Q/block's
four-AP form bound. Supply the hard determinant and the compression
spectrum jointly on those links to (C1)–(C3). This is the
mathematical interface to the port. The Lean files here formalize
finite sublemmas independently using Std. There is no direct import
of the assembled tree or formal proof of the analytic integrations.
Frozen donor toolchain Lean 4.32.0, Mathlib
`81a5d257c8e410db227a6665ed08f64fea08e997`. No donor text is included.

## Dependencies, failed approaches and limitations

* (P1)–(P8) use A/measure_and_chiral, A/spectral_mass, A09
  (A/nonabelian_center_index), F/anchors and Q/block (B1)–(B3).
  Apart from positivity of endpoints they need no pressure.
  Multiplying a constant per low mode would be inadequate with
  an unbounded count. Changing the hard subspace by powers of
  the positive compression gives summable error at the required
  height. Aligning the spectra does not align their two probability
  laws. Replacing $E_p$ by a bare coarse Wilson operator or dropping
  the hard factor would lose this conclusion.
* (C4)–(C5), the automatic singleton estimates and the truncation
  scales use PI/diffuse (F1) and §2 with R/pressure (P1), including
  the folded thermal, frame, smooth and depth assumptions there.
  This is only a bound on the number of orders needed and on a
  tail. (C7), (C9) or the spatial hypotheses are additional. They
  require *signed* connected quantities under the two different
  conditioned top laws. No analyticity radius or level repulsion
  for the interacting law has been assumed implicitly.
* (H1)–(H4) use the same lower integral and F/pressure (3), (5)
  and §1 item 1 **at zero mass**, plus the cut moves of F/sources
  74–85. Probe factorization holds only for the specified pure
  reference. Conditional uniformity of each probe alone would
  be insufficient. For example two independent uniform ranks
  can both be replaced by their common sum modulo one, with both
  conditionally uniform but identical. This is why each probe
  uses only its own mask and the joint exterior. Under a determinant
  tilt all dependence is retained. The entropy control is for
  limited histories. It gives no uniform estimate over all exteriors.
* (X1)–(X6) require the fixed-smooth references and convergence
  assumptions of P/degree, F/anchors and PI/diffuse (F3), the
  reverse clutching path of PI/islands, and PI/determinant
  (D1)–(D7). The removals and the conditional Haar estimates
  use PI/geometry (G2) and PI/repair §§2–3. The stated fitted
  number uses the same slope input as PI/receipt, including
  A/overlap_occupied_running_dec24 (4) and the original AP
  trajectory hypotheses. (X7)'s final negligible-cost statement
  also uses (C4). (X1)'s divergence occurs for a family of
  actual gauge fibers, with no extrapolation to typical mass.
* A/two_sided_low_mode_count (1) reaches a curvature-dependent
  floor containing a constant times $N^{-1}$. Here
  $Nt\to0$. A/running_physical_mode_count,
  A/running_uncapped_logarithmic_spectrum (1) and
  A/terminal_spectral_probability concern other readings
  including thermal normalizations and a terminal projection.
  None identifies the required residual correlation. The
  [#1628 positive-sea clarification](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1628#issuecomment-8190664690)
  concerns a mass-dependent subtraction, unused here.
* An actual estimate of (C7) with (C9), or the alternative
  correlation bounds in (S3)–(S7), is still missing. One can
  instead try a signed bound on a fixed positive reference
  fraction of the histories in (H1). No bound on the required
  clipped odds $L(t)$ follows here. No regrading, equality between
  inequivalent sectors, complete source estimate, continuum
  conclusion or volume limit.

## Technical review

Three inherited-model AI workers derived separate pieces. The
spectral worker supplied the pencil and its exact checks. The
gauge-history worker supplied the entropy and matching proof
and its checks. The geometry worker supplied the conditional
obstruction (X1)–(X6), its bounded-count root test and fixtures.
I derived the occupation and spatial comparisons, the deletion
estimate (X7), the Lean modules and defect checks, and reviewed
the three contributions.

The geometry worker independently challenged the pencil and
occupation truncations. The spectral worker checked the
obstruction and history estimates and found the needed probe
locality condition. The history worker checked (X1)–(X6),
(C1)–(C9) and (S1)–(S7). Revisions include the locality
restriction, the recorded random translate when symmetry is
absent, the distinction between integrated and pointwise
divergence, and the separate-law versus matching conditions.
The proof of the pencil uses the hard subspace directly,
avoiding an invalid unrestricted compression of an inverse.
The obstruction uses an average over possible box centers
to preserve the $N^{-2}$ localized size of the kernel.
This review was within the same AI family. No external
referee, scientific acceptance or formal verification of
the paper estimates is claimed.

## Replay

Run `python3 -I -B -W error replay.py` here with either toolchain
on `PATH` to reproduce the finite checks without any other packet.
The complete input-audit commands in this environment were

```sh
set -e
for x in 19 32
do
  PATH=/tmp/pf-build/lean-4.$x.0-linux/bin:$PATH \
    python3 -I -B -W error replay.py \
      --repository /workspace/ce-1655 --first /workspace/pf-1655 \
      --second /workspace/low-1655 --pressure /workspace/ce-1655 \
      --pressure-zip /tmp/fq-input/packet.zip --port /workspace/ce-1655 \
      --donor /tmp/pf-up --words /workspace/pw-1655 \
      --quartet /workspace/ce-1655 \
      --quartet-zip /workspace/scratch/fq-deliver/issue-1655-first-quartet-integral-exact.zip \
      --protected /workspace/ce-1655 \
      --protected-zip /workspace/scratch/pi-deliver/issue-1655-protected-index-weight-exact.zip \
      > replay4$x.log
done
```

[4.19 log](replay419.log) · [4.32 log](replay432.log) ·
[audit output](axioms.txt). Python 3.12.14, SymPy 1.14.0.
[The driver](replay.py) compiles each library module using
`lean -o` in a fresh temporary `LEAN_PATH`, then runs
`lean Audit.lean`. All 37 named public declarations have
identical audit output under both versions. Only `propext`,
`Quot.sound` and `Classical.choice` or subsets occur. The
checker rejects omitted audits, warnings in library modules,
new axioms and proof placeholders.

* [Defect](Defect.lean) proves the signed polynomial recursion,
  exact recovery at full order and the radius-weighted tail
  interval for arbitrary length and finite mixtures. Use scaled
  squared heights $a$, thresholds $t^2,y^2$ in the same units,
  and `loss` equal to the difference of floors. `cut` with
  argument $J+1$ keeps orders through $J$. The consumed factor
  is the full top product, so `tilted` works before normalization.
  At positive integer radius `bill` is the sum of absolute weighted
  terms. For real radius in (C5) one may round it down, preserving
  the asymptotic exponent. The AC norm and limiting step are
  proved on paper.
* [Comparison](Comparison.lean) proves the directed product-law
  identity `crossed` before division and the weighted spectral
  covariance `rayleigh` used for (P3). For spectral weights
  $w_i$ at heights $a_i$, the latter reads
  $(\sum w_i a_i)(\sum w_i a_i^2)\le(\sum w_i)(\sum w_i a_i^3)$.
* [Variation](Variation.lean) proves the finite absolute and
  positive-part comparisons of (P8). `goodBin` makes one bin
  from two sets of likelihood weights with a discrepancy
  allowance and ordered fine/coarse counts. `sweep` sums the
  signed error plus twice the price across arbitrary pairs of
  bins. Rational finite identities use common denominator
  clearing. Passage to real weights and integration uses the
  explicit inequalities in the proof. [Audit](Audit.lean)
  includes tests with exact zeros, tied heights and a negative
  partial polynomial.

All Python checks run with isolated imports and warnings as
errors. `check_pencil.py` checks 12 exact rational pencils,
96 inertia tests and a rank-changing floor law.
`check_history.py` checks both parities, log-score derivative
polynomials, endpoint signs and matching identities.
`check_defects.py` checks 24,864 signed truncation cases,
12 exact sweep pieces, seven spatial cumulants with noncommuting
quaternion blocks and five sensitivity cases.
`check_obstruction.py` includes 256 actual side-two flat AP
holonomy configurations covering all 36 even labels, 5,180
multiplicity and floor comparisons and the Haar sweep incidence
for sides two through six. The side-two check is a separate
finite regulator diagnostic. The small algebraic matrices and
the two-law tests do not estimate a gauge integral.
