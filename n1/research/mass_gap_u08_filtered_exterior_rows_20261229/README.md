# Resolving spectral endpoints of the complete retained fermion vector

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · D01.2 · XuGap U1.U08 research

Li Botao, human operator. OpenAI Codex GPT-6 `/root`, proof
and Lean author, 29 December 2026 UTC.
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2626ba05867d737cdfd5a6bf0c4c466e6c7a78a).

## Result

At fixed period and retained level, leave **all** slots of the
retained fermion vector available as uncut arguments. Resolve one
or two additional ordinary arguments into the whole original
spectral heights of the fine overlap. Keep the signs within a
Pfaffian at a given tuple, then sum the norms over tuples **before**
averaging over the physical history. With the inputs below, the
following bounds hold on one choice of the delayed trajectory.

* **One endpoint.** The cost is eventually at most $x_N^\sigma$
  for every fixed $\sigma>0$. There is a stronger divided second
  moment and an event bound with the square root of the complete
  positive weight of the event. There is no charge restriction.
* **Two endpoints.** The same subpower bound holds on the
  components whose **remaining** retained slots have chiral charge
  two modulo four. It also holds after orthogonal projection off
  the uncut retained vector on each history. The two labels can
  be chosen independently, including coincidences.
* **Without that test** the full two-endpoint sum is the
  parallel scalar sum in [Filtered (8)](filtered.md) plus a
  nonnegative error with the same subpower bound. A six-slot
  example shows why discarding this scalar is invalid even with
  independent rows, a well-conditioned Gram matrix and fixed
  mass-independent bare weights.

All statements apply at any fixed degree in the retained output.
They include bounded joint multipliers and grouping into measurable
cells, and the contact estimates of [Transfer §3](transfer.md)
when the displayed ordinary slots survive. They require no
lower bound on the smallest height or vacuum probability.
There is no uniformity in period, number of retained levels or
degree, and no permission to mask each matching separately.

## Proof

Let $N_*=\|\xi\|$ be the norm of the uncut exterior vector in
vacuum units, $O$ the positive odd complete-line sum, $D_0$ the
retained complex dimension, $m=a\rho$ and $R$ the bound on
the comparison endpoint norms. Write $X$ for the one-endpoint
sum and $Y$ for the tested two-endpoint sum. On one draw,
$$
       m X^2\le 2D_0 R^2 N_* O,\qquad
       m Y\le (3D_0+1)R^2 O .
$$

1. [Columns](columns.md) separates the two positive readings
   by the parity of the number of complete lines. The mass
   expansion separates the retained vector by chiral charge.
   A trace against exterior multiplication sees only the cross
   terms of those two classes. The single odd derivative then
   pays the inverse mass after integration.
2. [Filtered](filtered.md) separates two creations into an
   orthogonal term controlled by the first estimate and one
   component parallel to $\xi$. A singular row estimate pays
   this last term after testing against the odd weight.
3. [Transfer](transfer.md) gives the comparison back to the
   original rows, the common choice of onsets and the physical
   contact factors. Gauge invariance is used on the *sum* of
   all odd complete occupations. It need not hold for a single
   colored subset.
4. [Example](example.md) constructs the two-height obstruction.
   One cell has expectation at least $1/(4w)$ as $w\downarrow0$
   while the uncut six-slot mean tends to zero. This tests an
   inference from the indicated estimates. It is a finite
   example without the physical Wilson ensemble.

The [earlier error estimate](../mass_gap_d01_unbalanced_and_single_filtered_tv_dec29/README.md)
and [PositiveHistory](../overlap_adjoint_20261205/PositiveHistory/physical.md)
are used to change the displayed rows. The
[critical line bound](../overlap_adjoint_20261205/CriticalHeights/values.md)
allows individual pairing masks with weights on additional
lines. Here all the other retained arguments stay unweighted
and uncut, with their actual relative signs. The complete mass
expansion and retained norm package integrated in
[#1710](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1710)
is complementary work after this pin. This build imports
none of its local modules.

## Physical inputs and scope

Use periodic $SU(2)$ links, the original Wilson law and collar,
trivial imposed center, angle zero, four antiperiodic spin axes
and a single adjoint Majorana Pfaffian. Use the positive sea
$D_m=D+m(1-D)$, $\rho=L^{-\lceil\sqrt u\rceil}$, both masses
going to zero, with the common reference fit, local mass-dependent
subtractions and one vacuum denominator. Take the cutoff limit
at each fixed period before the volume limit.

The physical applications are conditional on
[Start](../mass_gap_d01_vanishing_sea_mass_20261229/start.md),
[Source](../mass_gap_d01_vanishing_sea_mass_20261229/source.md),
[Response](../overlap_adjoint_20261205/CriticalHeights/response.md),
[Chirality](../mass_gap_d01_common_residual_trajectory_20261229/chirality.md)
and the cited startup, index, integration, trajectory, comparison
and marked estimates. These include the cited adjoint applications
of the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob `693327be07b624cd7c98344da10f6c6bab533fbb`,
§§7–16, 48 and 118–127. Zero mass is used for the unfiltered
Taylor argument. No comparison of sharp readings to a massless
inverse on each history is needed. The unrestricted scalar in
Filtered (8), additional spectral labels and the interacting
mass gap remain open. No change to either score is proposed.

## Replay

[Draw](Draw.lean) lists the finite field, charge, frame,
canonical anticommutation and evaluation data used on each
draw. [Physical](Physical.lean) integrates the resulting prices.
[Conclusion](Conclusion.lean) proves `ExteriorRead.original_prices`
with the response, comparison and rate hypotheses displayed.
[Event](Event.lean), [Contacts](Contacts.lean), [Cells](Cells.lean)
and [Remainder](Remainder.lean) give separate event, contact,
joint-bin and exact residual steps. [Fibre](Fibre.lean) proves
the fixed-weight example identities. The identifications with
the physical exterior algebra, the normal frame construction,
the path integral estimates and the onset selection are written
proofs. They are not derived from the path integral by this Lean
build.

From this directory, with the pinned sibling XuGap dependencies
built and the input commit available locally, run

```sh
python3 -I -B -W error -u check_exact.py
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error -u verify.py --out /workspace/scratch/ew-formal-3 --jobs 1
```

Give a fresh directory for `--out` or omit it. All three passed.
[Exact tests](check_exact.py) ran 9,288 checks in 51 groups
including 1,000 two-endpoint comparisons with direct Pfaffians
and 48 independent-row cases. The clean Lean 4.19.0 run
(`6caaee842e94`, `-j1 --trust=0`) checked 25 modules,
then all 137 declarations together in one public import.
The reports matched individually, with allowed axioms
`propext`, `Classical.choice` and `Quot.sound`. The
[verifier](verify.py) produced these SHA-256 values.

| Scope | Digest |
| --- | --- |
| 134 pinned repository inputs | `2e1faca8e681ab8979fadf08b832d9966f32b73594cc0fac3c417d192b786540` |
| Source, import and report manifest | `dd6276084caf552c3e519b1c2a299210cf67247cb17b95458c75ecdbd03c857a` |
| Sorted public reports | `989b41182b4b9b74f857d03f33b3dd7be21e3e52afb15debfe40f0aefebcf9fd` |

Independent scope review is requested, especially for the parity
split in Columns §2, the scalar in Filtered §2 and the weighted
contact argument in Transfer §3.
