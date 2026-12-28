# Original finite measure, contacts, zero modes and the sign of the mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · adjoint overlap · 28 December 2026 UTC

Li Botao is the operator. OpenAI Codex GPT-6 `/root` wrote the proofs, tests and exposition. The signed reviews linked below are by OpenAI Codex GPT-6 `/root/contact_review`, a distinct same-family internal AI reviewer. The kernel checks and the AI scope judgments provide different kinds of evidence. There has been no external human refereeing.

## What the finite theorem supplies

Start at [FiniteMeasure.lean](FiniteMeasure.lean). In `XuGap.OriginalMeasure`, `finite_laws r` constructs `OriginalFiniteLaws r` for **every** original U01 finite regulator. `every_finite_stage` binds the original dependent sequence and `actualU1CutoffSource` to this same formula. There is no assumption of positivity, invertibility of the massless operator, a selected gauge sector, or an independent reference law.

* The ordered Pfaffian is real and nonnegative on the nonzero gauge-weight domain at the specified zero bare mass. The full product-Haar vacuum integral is strictly positive. The empty request is one. Its gauge marginal is a probability measure.
* The other source integrals retain **all** gauge configurations with their full undivided source polynomials. At a singular field the vacuum Pfaffian may vanish while a source word survives. Exact saturation, the signed index and joint finite flags are treated before gauge integration.
* The literal spin, color and site labels are kept. All original physical rows, continuous gauge mixtures and arbitrary finite equation insertions have integrable representatives. The recurrence resolves the contact with every other row, in any position, with the fixed field order and the original denominator. It is valid under further scalar tests and measurable restrictions.
* A separate [mass-reflection theorem](MASS.md) determines the sign for **every real mass** at each admitted field. At any one positive mass, equality of the two opposite-mass partition functions is equivalent to four-divisibility of every admitted index. The equivalence leaves the two conditions undecided.

The law for U01 stays at zero mass. The auxiliary real mass is a parameter of an exact polynomial identity. A pointwise vacuum quotient, a small-mass limit of normalized source ratios, and a conditioning on the regular stratum would each require extra arguments. None is used here.

## Inputs and order

The base commit is `bfb7a921d0057696512c8b93a2c8dcc48c003eb8`. The [five original finite modules](../mass_gap_u01_finite_input_20261228/) fix the actual compact SU(2) links, adjoint action, normalized product Haar, plaquette collar, equal even side $n\ge2$, four antiperiodic fermion seams, spacing $a>0$, $\beta\ge0$, Wilson sign series and finite Grassmann functional. [Fourteen admitted-domain modules](../mass_gap_u01_admitted_spectral_20261228/) supply the gap, sign, continuity and integrability proofs. Those files and the original denominator are unchanged. The analytic convention is [measure_and_chiral.md](../overlap_adjoint_20261205/measure_and_chiral.md), blob `1fd51842e3580d4434ec28a75565c891257b1d13`, in particular §§1–4 and 7–8.

Write $\Gamma=\mathrm{chir}$, $D=(1+\Gamma\,\mathrm{polarity}(H_W))/2$, $D_m=m+(1-m)D$, $A_m=CD_m$, $w=\mathrm{gaugeDensity}$. There are $12n^4$ ordered Majorana coordinates. Let $W_A(f)$ denote the native ordered word with rows $f$ and no source sign included. The original functional on a degree $d$ list is

$$
 Z_0=\int w(U)\operatorname{Pf} A_0(U)\,dU,\qquad
 \mathcal F(f)=\int \frac{w(U) W_{A_0(U)}(f(U))}{Z_0}\,dU .
$$

The arrow from the first formula to a probability law applies to the gauge marginal. In the second formula the denominator is global. The left-source coefficient acquires $(-1)^{d(d-1)/2}$ once for the entire list. Odd or oversized lists vanish. A permutation multiplies by its sign. Identical rows give zero. [PhysicalOrder](PhysicalOrder.lean) and [PermutedContacts](PermutedContacts.lean) prove the pointwise and tested versions.

## Proof map and review pins

All U02 Lean files at `07fc010c8d943dfb7f1e99ba4a310193a3e9816e` are listed in build order in [PINNED_AUDIT.json](PINNED_AUDIT.json). Each row below adds a disjoint tranche. The reviews contain the full commit and tree pins, independent checks, assumptions and limitations.

| Last proof commit | Reports | Conclusion and review |
|---|---:|---|
| `d2954e9a` | 77 | [Ordered word recurrence, orientation and nonzero Pfaffian criterion](ordered_review.md) |
| `3b733665` | 68 | [Actual charge, fixed reality, skewness and massive orientation](vacuum_review.md) |
| `89990873` | 56 | [Free antiperiodic invertibility, Haar support and strict positivity](partition_review.md) |
| `5e120a22` | 44 | [Original gauge marginal and physical equation insertion](contacts_review.md) |
| `0d8a8e01` | 58 | [Actual nullity, mode detection, saturated determinant and sectors](mode_review.md) |
| `0c5029cd` | 59 | [Even signed index, eligibility and the site flag rule](index_review.md) |
| `4d376b4b` | 48 | [All-rank congruence and axial source law](axial_review.md) |
| `7ceb85fd` | 70 | [Mass factor, reflection, quarter angle and partition comparison](mass_review.md) |
| `07fc010c` | 44 | [Mixed coefficients, arbitrary equation slot, cell support and finite-stage theorem](mixed_review.md) |

The separate [original denominator argument](../mass_gap_u02_original_denominator_20261228/) at `3d02145f` on main supplies a cross-check of the shared endpoint. This packet develops its own route from the contact recurrence and does not import that proof. The two treatments of the same denominator count once.

A second packet on main gives the [sector and source calculation](../mass_gap_u02_sector_source_contact_20261228/) at `b13eebdf`. Its [independent review](../mass_gap_u02_sector_source_contact_20261228/REVIEW.md) calls for an additional occupied-state formulation and positivity of paired words. The [internal scientific scope decision](scope_dec28.md) on this packet applied the earlier U02 criterion to the original finite functional. Its suggested transition predates the later diagnostic entry on main. The scope of this packet ends with the original functional. A decision on the stronger centered-source conditions needs separate evidence and review.

## Reproduction

Run from a full Git checkout. The U01 verifier reads its pinned historical object. Use the repository's Lean 4.19.0 toolchain with the checked-in Lake manifest and the package checkouts at their pinned revisions. With `n1/research/mass_gap_formal_20261227` as the project, ensure the package build contains the U01 imports and `Mathlib.LinearAlgebra.Trace`, `Mathlib.Analysis.Normed.Algebra.MatrixExponential` and `Mathlib.Data.Real.Sign`.

```sh
p=n1/research/mass_gap_u02_finite_measure_20261228
python3 -I -B -W error "$p/test_verify.py"
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error "$p/verify.py"
```

Use `--project` to point to another checkout of the same pinned Lake project with dependencies already built. The checker at `53d1a3be` reads the bytes of all 19 old and 96 new sources, validates the forward import order of the new modules, then writes a fresh overlay containing only those sources and their newly generated object files. Its Lean path adds only the pinned package libraries. It runs `lean -j1 --trust=0` for each module and compares every reported declaration to the fixed inventory. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The expected counts are 227 prior and 524 new reports. The 13 Python tests include wrong bytes, a changed sign, missing modules, output substitution, duplicate reports injected axioms and exact disjoint review coverage. The source-only check cannot stand in for the Lean replay.

The [full build log](ROOT_AUDIT.txt) records the 28 December 2026 UTC replay of the above sources and checker, code and manifest identical to `109f49619352006c4c2a4f4fd1fb4d70b6f704c1`. The command used the project option `--project /workspace/susy/n1/research/mass_gap_formal_20261227`. The run completed at 10:42 UTC with all 115 fresh modules, 751 declarations and only the standard axioms. The separate direct review, described in [scope_dec28.md](scope_dec28.md), used 85 independent recompilations and an imported axiom check for the first eleven new modules.

## Boundary of the result

This is evidence for the **finite** diagnostic U1.U02 conclusion. The [contact guide](CONTACTS.md) details domain and support qualifications. The proof gives no uniform lower bound on $Z_0$ along a trajectory, no multiscale rare-event estimate, and no renormalization of physical composite products. The prior scalar fit, interacting block estimates, continuum limits, reflection positivity, physical-sector identification and unconditional spectral gap must still be supplied for their respective claims. A discrete change of variables alone gives no locality, no renormalized mass protection and no supersymmetry restoration. No official assessment, completion target or grading rule is changed here.
