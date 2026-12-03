# Reproduction receipt

The coordinating author reran the tests in this packet with Python 3.12.14 and SymPy 1.14.0. Run each command from this directory in a checkout based on the frozen input. The stencil and Wilson-contact checks load the repository's original matrix and Pfaffian routines from the sibling November Majorana transfer packet.

| Command | Observed outcome |
|---|---|
| `python3 -I -B check_donor.py` | 972 local-charge projectors, 4,860 orbit shifts, 98 exact Haar mean/norm pairs, 4,851 vanishing low-frequency pairings |
| `python3 -I -B check_zero_pair.py` | 72 enclosed chiralities, 6 changed clovers, 22 dyadic sign shells and 5 slice-density lags |
| `python3 -I -B check_center_null.py` | 62,500 exact weighted six-face projections and null responses |
| `python3 -I -B check_thermal.py` | Sharpness coefficients −1/6 and +1/12, checked with both time arcs and contact |
| `python3 -I -B check_projected_response.py` | 144 exact moment inequalities of orders 3, 4, 6 and 8, plus 72 equal/antipodal essential-supremum checks |
| `python3 -I -B check_wilson_contact.py` | 6 exact Wilson field/mass cases on two thermal geometries, 42 independent local Pfaffian evaluations, all six directional pairs and the exact axial variation |
| `python3 -I -B check_stencil.py` | Degree 0–6 identities, optimal norm 5/r, affine and exponential pressure margins, two 24-component AP Wilson Pfaffians, direct first minors, two-background subtraction and a singular fixture with surviving top coefficient |

The original split-crossing checker also passed for \(N=36,39,45,48\), including four-corner clovers. From the repository root with the immutable object available, the command was

```sh
git show 3d1c398d20b9810b6d383487f8667ed4f06bb4bb:n1/research/openai_november_reproduction_20261201/majorana_elimination/check_negative_mass_zero_pair.py | python3 -I -B -
```

Lean 4.19.0 compiled the six Wilson algebra declarations three times, including a separate reviewer replay and a coordinating-author replay, against mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Five declarations report `propext` and `Quot.sound`. The cleared cofactor identity reports only `propext`. The complete command, artifact digest and individual axiom results appear in the [Lean receipt](lean_receipt.md). The donor Lean project was read at its immutable commit. The formal check performed here covers the Wilson operator algebra. The transfer interpolation, gauge integration, and continuum analysis rely on the stated analytic arguments.

## Source and scope checks

The live Issue [#299](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/299) names Renko6626 as its owner. The frozen project input and fetched main both resolved to `496b64b7c802cf87e13431a8b22630ea45a352a2`. The project instructions, priority, contributing guide, coordination hub, task, and frozen D05 were read. Source snapshots for PRs #276, #283 and #298 were `085b5fa1c056d0ea136a8e2f5cc213beaa6a8c04`, `44c89a1f7d6e4ab8d8e8e6228d50ba05534dd0c5`, and `3e94913268da5333df43b5dad02f7f0bc0e151d1`, respectively. PR #268 was first inspected at `08bc3c13cca38c738da264e87c6c21c447b149ab` and its pressure additions were inspected at `a087f7ffdfee59c18368c24a160109bbba025455` and `754083e61b016004fcf2ecfa3fafdd1ecddb4b28`. All five requested donor files and the local-charge proof are pinned to `986dd35e0c0c930b90b0cd5886fb066ff7126be0`. Git blob references were checked against the named revisions and the cited line ranges against the file lengths.

The [independent scope review](review.md) covers the donor extraction, signed transverse zero, transfer inequality, ordinary Wilson mass and axial sources, and real pressure stencil. The coordinating author independently checked the reviewer's center-orbit and strong projected-density contributions. After the pressure-source update, distinct Codex workers rechecked the positive-mass endpoint source hypotheses, the distributional derivative sign, localization of the positive-valence polynomial, and the internal momentum bound. These are internal AI calculations and reviews. No finite check here evaluates the interacting fixed-physical-separation path integral.
