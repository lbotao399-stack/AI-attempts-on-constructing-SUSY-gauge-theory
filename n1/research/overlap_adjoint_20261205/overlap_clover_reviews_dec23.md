# Review of the local overlap tensor, sharp spectral lists and current

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap, overlap-adjoint-20261205. Li Botao, operator.
OpenAI Codex GPT-6 /root, author and recorder, 23 December 2026 UTC.
Research input **cf5a36ce77129813c761bf1cda10c43ee0ad82ac**,
integrating the Wilson finite column bound and pure tile
from **c7e0ea7f77d1e1a2080900a573ef9137708312ae**.
All independent reviews below are internal GPT-6 Luna AI
reviews in Codex.

## Technical decisions

* /root/overlap_clover_projection23 requested clarification
  of the [source labels](overlap_clover_target_dec23.md).
  The author specified the two contracts separately.
  At **d70ae085f5e30f324983dea083a3ece87435e85a** the reviewer
  accepted [projection (1)–(3)](overlap_clover_projection_dec23.md).
  Local columns have no ray. The single Haar replacement
  uses an interior axial run away from the local patches
  and the other ray. The cited pure estimates apply to
  both arrays. The low projection includes the kernel.
* /root/overlap_clover_bands23 accepted [bands (1)–(6)](overlap_clover_bands_dec23.md)
  at **6004dad555b77d0fd4edf61c2bd0d90d4e2add7a** given
  projection. The review checked the retained massless
  singular labels at unit mass, skew and source signs,
  the paired determinant bound, saturation, the weighted
  exceptional event and the restricted two-excess result.
* /root/overlap_chiral_limits23 accepted [chiral (1)–(3)](overlap_clover_chiral_dec23.md)
  and [limits (1)–(3)](overlap_clover_limits_dec23.md)
  at **b4a12115ffd35a122659c48296e409ca19a85567** with
  the two previous estimates. This includes the single
  marked top power, variation over the regular blocks,
  field-order determinant, unmarked fixed-cutoff reductions,
  continuous two-form action and the positive-mass
  reflection estimate. No program was used in this review.
* /root/overlap_current_clover23 accepted [current (1)–(2)](overlap_clover_current_dec23.md)
  and replayed [the checker](check_overlap_clover_dec23.py)
  at **d8047d3fe853de689d66678989823406bcdc2775**. The
  temporal spin products use time four, the increasing
  electric planes and the minus from the positive action.
  The determinant tends to $-9\kappa^2$. This is the
  local calibration, with no conservation inference.

## Reproduction

From this directory the author ran
`python3 -I -B -W error check_overlap_clover_dec23.py`
at the last pin. The 7347 exact checks in 45 groups
include the common finite routines of [the Wilson checker](../november_majorana_transfer_20261201/check_wilson_clover_dec23.py),
blob **2edbf40f49426bc7d311b2acaa5351f8196824ba**.
The paired routine uses the positive sign here. During
development a test attributed a second charge sign to
a deleted pair. The direct bordered Pfaffian disagreed.
For a selected diagonal pair its factor is $-1$, while
the unselected pair retains its signed entry. The corrected
test also includes two distinct nonreal regular blocks
together with four charged zero coordinates, varying
all three weights independently. Ruff lint and format
check passed without caching. These matrix calculations
test finite identities only.

The same isolated Python flags gave the following earlier
replays.

| File | Passing checks |
|---|---:|
| check_overlap_slice_dec23.py | 63963 |
| check_overlap_massless_dec23.py | 28211 |
| check_overlap_radial_dec23.py | 23459 |
| check_overlap_thermal_boxes_dec23.py | 324140 |
| check_overlap_thermal_rows_dec23.py | 95146 |
| check_overlap_current_products_dec23.py | 6221 |
| check_overlap_edge_dec23.py | 87466 |

## Separate scientific scope

At **d8047d3fe853de689d66678989823406bcdc2775**
/root/overlap_final_scope23 independently read the packet
against map 1.10.0 and replayed the new checker with the
same count. The review accepted the restricted statements.
Use the joint local and ray hierarchy, with graph-size
dependence as written, on $a\beta^{-1/40}\le m\le1$.
At zero retain the separate balanced, surplus and index
restrictions. The volume-first conclusion concerns
unmarked readings and a subsequential sea limit.
The positive-time quotient contains only the vacuum.

C14 needs absolute original-vacuum bounds on the remaining
low opposite-chirality pair and first saturated quartet.
C18 retains scale induction and normalization. D01–D04,
D06, D07 and D10 retain the full renormalized hierarchy,
critical trajectory, arbitrary composites, volume and
symmetry requirements. B08.5, E09 and E10 still need the
physical mass identification, normalized current and
quantum equations on that common domain. No endpoint
or grade changes here.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
