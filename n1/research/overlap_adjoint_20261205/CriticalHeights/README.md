# Absolute spectral values on the critical height scale

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task
`overlap-adjoint-20261205`, adjoint overlap D01.2 and separate U1.U08
diagnostic. Li Botao, operator. OpenAI Codex GPT-6 `/root`, author.
29 December 2026 UTC. [Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/fa2570c4ae00f0642eebfcf563eb750bad8ab5b1),
including [PositiveHistory](../PositiveHistory/README.md) from
[#1649](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1649).

## Result

The [previous U08 review](../../mass_gap_d01_original_critical_log_source_and_borel_20261229/U08-frozen-criterion-independent-half-grade-scope-dec28.md)
left the absolute value inside the critical annulus open.
PositiveHistory controlled the **comparison error** there.
Here we bound the **value** on the same positive law.

1. [Response](response.md) gives the inverse-row second moment
   $C\beta_N/a$ with the actual inverse coupling $\beta_N$ and
   lattice spacing $a$. An opposite pair below $aA/\beta_N$
   has absolute mean at most $CA$ at a fixed observing level,
   with the kernel included.
2. [Values](values.md) bounds arbitrary joint sharp cells. Two
   unrestricted pairs can be chosen **after** seeing the whole
   tuple. For the remaining pairs use the weight
   $\min(1,x_N c/a)$ at each original height $c$, where $x_N$
   is the running reference variable. For fixed degree, on a common
   permissible choice of schedule the absolute variation is at most
   $x_N^\sigma$ eventually for every $\sigma>0$. The same conclusion
   holds without weights when at most two heights lie below
   $a x_N^{-1-1/J}$ at plateau $J$. With no exempt heights an
   uncut physical remainder including contacts is allowed, with a
   bound on rare events in its positive source measure.
3. [Two cancelling heights](sharpness.md) prove that a third
   unrestricted line can cause divergence under just the moment,
   norm and bounded uncut data. They also separate the displayed
   power estimates from a constant bound. These algebraic examples
   do not decide whether the interacting lattice obeys a stronger
   estimate.

## Hypotheses

Use [Physical §1](../PositiveHistory/physical.md) and
[Start §§1–3](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md),
including the cited
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16, 48 and 118–127 and the original adjoint estimates.
Keep periodic gauge links, antiperiodic spin in all four directions,
the original positive orientation, one Majorana Pfaffian, all
admitted ranks and the selected $SU(2)$ overlap trajectory.
Use the same $D_m=D+m(1-D)$ at $m=a\rho>0$ in the sea and all
entries, with $\rho$ and $m$ tending to zero. Keep the fixed
reference coupling and [mass-dependent local Taylor prescription](../../mass_gap_d01_common_residual_trajectory_20261229/D01_COMMON_SCOPE_RECEIPT.md).
Only the unfiltered representatives are transferred across
prescriptions. Take the cutoff limit first at each selected period,
then the local period limit.

The estimates for the mass column, Taylor series, comparison rows,
measured rows and physical operators are analytic inputs. Lean checks
the implications at the declared hypotheses. The bounds with two
unrestricted lines require bounded external multipliers. They do not
give a uniform absolute bound on every critical value, arbitrary
unrestricted multislot saturation, a kinetic gap on the entire
unobserved space, a sharp comparison at exactly zero mass, or an
unconditional mass gap. No score change is requested.

## Replay

Run in this directory in a full Git checkout with the XuGap project's
pinned Lean 4.19.0 and Mathlib dependencies available.

```sh
python3 -I -B -W error check_exact.py
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error verify.py --project ../../mass_gap_formal_20261227
```

[The finite test](check_exact.py) uses the pinned exterior multiplication
routines from PositiveHistory. The 29,902 rational checks include the
response remainder, arbitrary joint assignments, both charge partners,
an independently expanded Pfaffian and the rare-event examples.
[The verifier](verify.py) checks the PositiveHistory Git tree
`d79dad92e09bb2b704a76d51bc0ee5f0d6c21d4e`, the extra source pins
and the previous inventory. It uses the same fresh serial replay as
PositiveHistory, with no prebuilt research objects. Another checkout
of the same pinned Mathlib project is allowed. The import consists of
152 previous modules and five new modules with 987 and 13 reports
respectively.

| Lean module | Scope |
|---|---|
| [CriticalLine](CriticalLine.lean) | Weighted counting bound on actual physical entries |
| [CriticalCells](CriticalCells.lean) | Factorization after majorization, two selected positions, arbitrary joint cells |
| [CriticalMean](CriticalMean.lean) | Second moments and same-draw event estimate |
| [CriticalStage](CriticalStage.lean) | Actual positive history, signed sum over all plans, integrated absolute value |
| [CriticalResponse](CriticalResponse.lean) | Taylor remainder, vacuum division and the retained row estimate |
