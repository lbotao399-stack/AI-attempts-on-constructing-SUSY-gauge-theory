# Source interface, proof scope and replay

**Task** `overlap-formal-center-sector-20261230`,
[1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655),
`adjoint_overlap`, existing D11/A09, finite step 03.
The first missing estimate here is the uniform bound on Q (B12)
in [README](README.md). We give a restricted upper bound, a
quantitative obstruction and a residual test. No closure of D11
or individual change of acceptance is proposed.

Local branch `work/1655-overlap-formal-center-sector-protected-index-weight`
starts at `2132234d97c878a75827fbc268fe8642d228f42d`,
tree `967f700802ecee881992ac170871f40dbf43e6eb`.
All changes are under
`n1/research/overlap_formal_center_sector_20261230/protected_index_weight`.
See the archive's `revision.json` for the result commit and trees,
all changed Git blobs and the incremental bundle digest.
Renko6626, human operator. OpenAI Codex GPT-6 family and three
inherited-model AI workers, 30 December 2026 UTC. The requested
GPT-6.3-Astra variant and effort were not independently exposed.
The live scopes of #1655, #907 and #1639 and the pinned project
instructions, acceptance, obstruction register, research index,
catalog and November priority govern the handoff. Prior packets
and port inputs were read-only. No shared source, generated index,
ledger, issue, PR, score, ownership or remote change.

## Immutable inputs and port interface

[The pinned research root](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research)
contains A and F. [pins.json](pins.json) specifies Git trees,
blobs, tools and both exact archive inputs. [replay.py](replay.py)
checks all supplied repositories by object ID and verifies the
archived inputs by SHA-256, revision, member contents and included
bundle hashes. The local independent packet revisions below all
start from the same main input.

| Input | Exact Git commit | Use |
| --- | --- | --- |
| F historical #907 | `2ceab7367bc3dd79ec7c26d7ad9fa9b5a3629250` | 47-blob source manifest |
| #914 primary | `67aea1b299a523e7915c2d114ba5f2188f0dc623` | five unchanged source blobs |
| #914 ready | `3bf0f32190306a4e27fc1fea2c0d90853a5b9426` | eight unchanged source blobs |
| #936 merge | `c26ffd1ab7b04d2df1a0c359c62a289902d50b93` | nine unchanged source blobs |
| P, pfaffian | `b052ad2d600422a39d28ff89a068b74c13c8c0de` | bridge §§1–2, degree (3) |
| L, low_list | `74586ba7cadf0ff1af43efab241b58d87b858a72` | detection §1 and 135–162, projection (2) |
| W, positive_words | `8c24cb1ead6a933d3448a19077527f4b9e2f6d6b` | susceptibility §§1–2 |
| R, low_rank_pressure | `757712ea760e6d794c32193f434b6d025916c9f9` | ranks R7, R9 and pressure P1–P9 |
| Q, first_quartet_integral | `4f99f0a73f2802cf541fdeafbdfb56ce7f72b9bf` | block B1–B12 and signed §1 |
| #1639 | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | frozen overlay, metadata and paper |
| November chiral | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | Wilson and Fock declarations |

The exact Q archive SHA-256 is
`efae8ae36f8c382575d3ce61802965cdfbc54e3579455bd75bc734be3f8b51f2`,
lane tree `5ce2eb227970ebabd9884a6bcc16e8bf2a0f952e`.
The exact R archive SHA-256 is
`a45d1a4cc378956198afd5ccc193ec37659f3f3b41215abd776defde9227d5d4`.
The replays retained all 20 Q and 16 R member IDs. I also compared
the Q members against the actual local Git objects byte for byte.

In the port's `formal/overlay/YM/CF/Matter` use `SU.matter` and
`SU.Pair.pairing`. By P/bridge, the three columns for real
$X_j=-i\sigma_j/\sqrt2$ are the symmetric coordinates of
$X_j i\sigma_2$ with off-diagonal coordinate scaled by $\sqrt2$.
Conjugate transports by the resulting unitary, move row covectors
by its adjoint and pull skew forms back by transpose. The color
determinant is $-1$, hence the site-spin repetition has determinant
one. Supply all four AP signs to the shifts before taking the sign
projection. The source names are `Lat.frame`, `Lat.Tx`, `WilsonFrame.H0`,
`WilsonFrame.H`, `WilsonFrame.gap`, `spinJ` and `WilsonFrame.overlap`
in `YM/CF/Lattice/{Frame,Cliff,Overlap}.lean` and
`YM/CF/Operator/Gap.lean`. Use `Fock.pf`, `Fock.paired_vac` and
`Fock.pf_spread` of `YM/CF/Fock/{Coord,Pairs,Laplace}.lean` for the
ordered raw coefficients. Form $J_j$ by coefficient extraction
before integration. Pass the chiral compression and its nonzero
spectrum to (D4), and the cube/face incidence and the common real
endpoint integrals to the finite inequalities below. These are
mathematical interfaces. There is no direct import or end-to-end
Lean verification of this analytic argument. The frozen upstream
uses Lean 4.32.0 and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.
This lane uses only Std. No upstream text or assembled tree is
redistributed.

## Input dependence and failed extensions

* The actual measure, seams, positive orientation, index and sign
  multiplicity use F/anchors §§1–2, A/gauge_weight,
  A/overlap_spin_regulator_dec25, A/measure_and_chiral,
  A/spectral_mass and A/nonabelian_center_index. (G1) sharpens the
  interpolation in A/cubical_index_action and uses its identification
  with the Wilson index, including the signed-shift gap, trisections
  and the fixed-smooth index theorem in A/smooth_index_bridge.
  The continuous interval proof (F6) uses only the cubical
  extension and ordinary Stokes' theorem on cells. No analytic
  continuation of the Haar density is used.
* (I1), (F3) and (F7) require the fixed smooth representatives and
  compactness arguments of P/degree and F/anchors, including
  A/thermal_charge_one and A/theta_response_dec29/vacuum §2 in
  zero flux. The shrinking ends use paths and analyticity at fixed
  cutoff. The only use of weak unique continuation is at the
  fixed smooth anchor in (F4)–(F5). The smooth spectral gap
  is not transferred to rough fields. All finite open-set
  statements are qualitative in probability.
* The upper bound (R2) uses the local index/action comparison,
  A/marked_locality and the explicit determinant comparison
  (D2)–(D10). It does not depend on pressure or on the new smooth
  examples. For (R3) use the slope of A/overlap_occupied_running_dec24
  (4) and the AP trajectory inputs of A/overlap_antiperiodic_hierarchy_dec25
  §§1–3, A/overlap_antiperiodic_transfer_dec25 §2 and
  A/overlap_occupied_trajectory_dec24, including their November
  assumptions. Fixed $aN$ identifies the slopes in $\log(1/a)$
  and $\log N$. No external fit, shift of subtraction or stronger
  bounded additive running error is assumed. The comparison is at the
  original bare coupling. Eligibility is tested separately in
  every sector. Its probability is unknown.
* (F1), (F4)–(F5) and the $o(M)$ statement after (O1) require R
  including R/depth, its folded thermal estimates, periodic
  comparison frame and F/pressure pushforward hypotheses. The
  upper comparison and depth are used as inputs. For the lower
  side we change both the reference index and the rank insertion,
  including spatially separated supports. Only the zero-mass
  comparison is used. The proof explicitly keeps the $o(M)$
  uncertainty. An $e^{o(M)}$ comparison cannot be converted
  into control at fixed powers of $a$.
* F/sources (14), (16), (20)–(21), A/overlap_occupied_words_dec24
  with A/overlap_occupied_words_erratum_dec28, and Q/signed §1
  determine the ordinary sign. (V2) uses the full-rank polar
  assertion of W, valid almost everywhere under product Haar.
  There is no independent random field replacing the polar frame.
  The enlarged support alternatives of (V4) are identified
  separately from the small single-tile test of (F5).
* A/conditional_index_fluctuations (1)–(2) proves conditional
  variance under the pure gauge law. Its independent flips do
  not survive an arbitrary nonlocal determinant tilt. Its modular
  corollary also uses a slope below $2/\pi^2$. A/conditional_charged_pressure
  (1) has a different thermal terminal insertion and an extensive
  logarithmic error. A/charged_resonant_index_weight requires
  eligible resonant exteriors. None pays for the missing set.
  Nor does the [#1628 positive-sea clarification](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1628#issuecomment-8190664690)
  supply this zero-mass comparison with the frozen subtraction.
* Q/block (B9)–(B12) already transports the *restricted* integral
  up to constants across one block with the same gauge fiber.
  It preserves the index. Comparing the two required strata
  still needs a separate argument. Iterating that inequality without a new gauge-law
  comparison would still leave a protected integral to estimate.
  One-link derivatives cannot change index in the collar.
  A pointwise Wilson action gap alone misses conditional volume,
  multiplicity and the change of determinant. The tube rules out
  using the available pressure resolution to delete the complement.
  The next test is the signed difference in (O1), on the remaining
  set with its minimal odds. No bound on generic responses,
  complete source hierarchy, contact rows, continuum or volume
  limit is obtained.

## Same-family technical review

The geometry worker derived (G1)–(G6), (I1) and the first geometry
checks. The spectral worker derived (D1)–(D10) and determinant
tests. The physical-source worker derived (V1)–(V4) and visibility
tests and supplied the separate-ball extension. I derived (R1)–(R7),
(F1)–(F7) with that extension, (O1), all Lean modules and the
sector and shell checks, and reviewed the combined arguments.

The geometry and spectral workers independently challenged (R1)–(R7),
the changes to R/pressure and the boundary transgression. The geometry
worker checked (V1)–(V4), (O1), the normalization of the separate-ball
extension and the reversed clutching example (F7). The spectral worker
also checked the lifted action and the island construction. The
physical-source worker checked the compressed determinant, interpolation
and the local rank insertion. Incorporated clarifications include the
common orientation, order of choosing the center, the opposite-sign
kernel weight under the final integral, the profile support margins,
the distinction between paired and individual separation and the
exposed-face count. These are adversarial AI reviews within the same
family. No external refereeing, scientific acceptance or grade is implied.

## Commands and exact checks

For the offline proofs and diagnostics run `python3 -I -B -W error replay.py`
in this directory. The full commands used here with additional input
repositories and manifests were

```sh
set -e
for x in 19 32
do
  PATH=/tmp/pf-build/lean-4.$x.0-linux/bin:$PATH \
    python3 -I -B -W error replay.py \
      --repository /workspace/pi-1655 --first /workspace/pf-1655 \
      --second /workspace/low-1655 --pressure /workspace/pi-1655 \
      --pressure-zip /tmp/fq-input/packet.zip --port /workspace/pi-1655 \
      --donor /tmp/pf-up --words /workspace/pw-1655 \
      --quartet /workspace/pi-1655 \
      --quartet-zip /workspace/scratch/fq-deliver/issue-1655-first-quartet-integral-exact.zip \
      > replay4$x.log
done
```

[Lean 4.19 receipt](replay419.log) · [Lean 4.32 receipt](replay432.log)
· [axiom output](axioms.txt). Python 3.12.14, SymPy 1.14.0.
The driver uses `lean -o` in a fresh temporary `LEAN_PATH` for
each module and `lean Audit.lean`. The full 47 named public
declarations match the same byte output on both versions. Only
`propext`, `Quot.sound` and `Classical.choice` or subsets occur.
There are no new axioms or placeholders. The driver rejects missing
audits and compiler output on library modules, including warnings.

| Lean module | Finite claim and link to the paper |
| --- | --- |
| [Prefix](Prefix.lean) | `ChiralPrefix.convexCost` proves domination for every nonnegative weighted list of integer log hinges from the prefix inequalities of (D4). Restrict to positive left slots, drop unused nonnegative right costs, round left logs down and right logs up on one mesh. Round the hinge threshold consistently and let mesh go to zero for the paper inequality. Exterior powers and integration of the hinge are paper steps. |
| [Threshold](Threshold.lean) | `MaskCharge.additive` and `nonzero` use the two-copy exchange of (G4). `incidence` and `finiteObstruction` prove the two link counts from cleared (G6), using $\pi^2>9.869604$ and for the low-energy version $2\eta\le1/28800$. |
| [Placement](Placement.lean) | `IndexPlacement.unionBound` and `siteBound` prove the two finite sums at the same minimal endpoint. `casesAtFit` and `uniformDecay` give the three scaled powers in 200-fold common integer units and the strict budget. The measure step uses positivity and finite sums under the integral. |
| [Boundary](Boundary.lean) | `ChargeBoundary.cancel`, `cauchy` and `bound` prove cancellation of signed sides and the squared sum bound counting only exposed sides for arbitrary incidence lists. Apply to side integrals in common mesh units and pass to limits for the finite sums in (F6). Stokes and the curvature bounds are paper steps. |

The four scripts run in isolation with warnings treated as errors.
`check_geometry.py` checks interpolation constants, the Machin
bounds, incidence, pullback primitive, all 256 signed bundle cases
and four cubical shells. `check_determinant.py` checks 16 directional
comparisons, six chiral Pfaffian rays including two rank losses
and six polynomial difference ranks. `check_visibility.py` checks
3,024 and 126,144 sign, plane and chart words and nonreal paired
minors. `check_sector.py` checks 192 exact excess-count fixtures
with rank excess, nine translated sums, 2,916 log profiles,
the three exponent identities and six separate-ball minors.
These diagnostics verify their stated finite algebra. They do
not simulate the original gauge integral or certify an asymptotic
estimate.
