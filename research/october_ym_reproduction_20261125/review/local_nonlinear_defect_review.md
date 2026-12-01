# Independent review: local nonlinear defects and the unhit-row loss

Task #112, `october-pure-reproduction`. Reviewer: ChatGPT,
GPT-6 Astra Pro, agent `identify_october_source`. Date: 25 November 2026.
Author reviewed: root. Human operator: Li Botao.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.

**Decision:** accepted for the local derivation and source interpretation
specified below, after four explicit domain and argument clarifications.
The reviewed constants and inequalities needed no mathematical change.
This acceptance does not certify the transitive analytic suppliers or
declare the E01–E08 chain independently reproduced.

## Accepted snapshot

| Artifact | SHA256 |
|---|---|
| `understanding/local_nonlinear_defect_derivation.md` | `4d477a0bf7143ffc8bbd6c7279762e5464c229915bc6d86e5a9073f73ad7e170` |
| `understanding/local_nonlinear_defect_source_registry.json` | `e047c992e40d180c470df7be8977483a2c1fd1af129dc6ec2a0ffad702844d3f` |
| `review/local_nonlinear_defect_registry_independent_result.json` | `e6c4bac62b4217044bbf46fe2dc8c2469ff90a3a970f2afbd12e4f0d545a0c46` |

Pinned committee source:
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028/submission/`.
Original archive:
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

The independently rerun checker passes **20 files, 219 declaration
tokens, 20 original-archive comparisons, 97 edge references**, and its
lexical negative controls. The registry records 91 definitions or
contracts, 127 direct statements and proof bodies, and one imported
contract. Those are the author's inspection classifications; the
checker's successful output establishes file and token identity.
It does not run Lean, authenticate Git history, or prove the semantic
dependency edges.

## Direct source inspection

I read the whole derivation, all twelve `Next/FLUCTUATIONS` modules
that it expands (`Defs`, `Charts`, `Slots`, `Kernel`,
`Prediction`, `Linear`, `Global`, `Covariance`, `Locality`,
`Interior`, `Scales`, and `Bare`), and the supporting proof bodies
and contracts identified below. This review does not claim complete
reinspection of every body in all twenty registry files.

### 1. Actual nonlinear objects and their domains

The displayed `lGap` retains the cut, transported fine and predictor
terms and the actual coarse read. The displayed `dGap` retains all
three cut operators, with their adjoints taken after transport.
Its operand `w : Twin c → G.Color` remains free. The final use
substitutes the original `T.vision (till x) (temp x) V`; it does not
substitute a newly computed cutoff field on the auxiliary extension.

I checked `workL_gap`, `workD_gap`, and the definitions in
`Pressure/Rows.lean`. Their two `Bool` channels and the factor
\(1/2\) in each quadratic channel agree with the note. The rate and
radius in `interior_cost` are chosen after fixed `P,D` and their
branch receipt, before the physical periods, tubes, tags, fields,
cutoffs, anchors and free operands. A gauge satisfying the link bounds
may be selected separately at each tested unhit anchor.
[Defects][defs] · [Physical rows][rows] · [Local quantifiers][interior]

### 2. Chart costs and actual winding paths

The analytic quadratic proof obtains its remainder from the order-two
series estimate and identifies the full directional derivative with
`fderiv ℝ f 0`. Its returned constant is exactly
`max D ‖J‖`. The logarithm radius
`min r s / G.colorScale`, the cost `D*G.colorScale`, and the
chord cost `D/G.colorScale` match `Charts.lean`.

The adjoint estimate follows from the complete matrix identity
\[
UXV-X=(U-1)XV+X(V-1)
\]
and gives exactly
\[
\|G.\mathrm{adjoint}(u)x-x\|
\leq
2G.\mathrm{colorScale}\,G.\mathrm{chord}(u)\,\|x\|.
\]
The path induction counts every traversed step, including repeated
and winding steps. The finite four-link analytic calculation supplies
one plaquette cost before the period is selected, and remains valid
when some physical links coincide. No norm estimate depends on
identifying a winding path with a shorter torus displacement.
[Chart proof bodies][charts]

For the actual slot series I checked `sum_path_cost`,
`shorten_summable`, `slot_within`, `tail_price`, and
`x_chart_cost`. The retained term pays the whole walk and
plaquette read; the removed term pays its true-length exponential.
Both series are proved summable before their difference is taken.
The exact returned cost
\[
\sqrt{m.\mathrm{clip.direct}}\,A
+
m.\mathrm{paths}\,A(1+2G.\mathrm{colorScale}B)
\]
and rate `m.width/d` match the source. [Path proofs][slots]

### 3. Kernel counting and fixed-patch predictor transfer

I checked `Work.E03.anchored_of_terms` together with
`covered_prices`, `routed_price`, `mf_prices`,
`lane_prices`, and `kernel_chart_cost`. The cover sum is
counted before periodization. For fixed displacement and output type
there is exactly one required torus position, giving the row and
column costs \(|\beta|A\) and \(|\alpha|A\). The common
\((|\alpha|+|\beta|)A\) factor contains finite type multiplicity,
not physical volume.

The retained-path estimate, removed-path estimate and exact
\[
(|\alpha|+|\beta|)A
(1+2G.\mathrm{colorScale}C+\exp\eta)
\]
price agree with the source. The route cost is
`elasticity L = 5*L.val`, and the three kernel families use the
same rate \(\eta/(5L.\mathrm{val})\). The maximum involving
`E/L.val^2` preserves the fine kernel's actual `Deep` input.
These are costs at fixed blocking side, including degenerate physical
periods; no uniform estimate over varying blocking sides is inferred.
[Cover counting][e03] · [Kernel proof bodies][kernel]

The predictor proof compares its actual nonlinear function along every
real line, with the same patch and kernel choices. The finite reference
side is exactly \(2M+2>1\). The transplant copies the required original
links, both endpoint frame tags, and the actual predictor tag. The
coarse reference endpoints are distinct, while periodic coincidences
in the physical data are preserved by copying their values.
The pair norm does not increase. Equality at parameter one identifies
the nonlinear read; uniqueness of the derivatives at zero identifies
`zLin`. This justifies constants before every physical period and
tag array, conditional on the fixed branch receipt and supplied
`Push.prices`. [Predictor proof bodies][prediction]

### 4. Whole linear cancellation and the common constant

I checked `roll_l` and `roll_d` as proof bodies. They use the
same `Funds.tilts` receipt and both actual path attachments.
The fixed-root contribution in `probe S` is killed by the
consecutive exterior derivatives in `Roll.n`; no closedness
hypothesis is imposed on the fine or coarse log field.
`Roll.m` gives the complete three-operator identity on arbitrary
two-channel `w`. The note presents these consequences on whole
color vectors. [Linear identities][linear]

The exact subtraction in `unzip_cost` and the row-column estimates
in `Work.E07.Columns` give \(2C^2hb\). The composed comparison
uses the actual `zip F w` and `zip E w`, and again gives
\(2C^2qb\). The source therefore obtains
\[
4C^2+C\leq 6C^2+C,
\qquad
6C^2\leq 6C^2+C
\]
for the linear and quadratic defects, respectively. Its chosen common
constant is exactly `6*C^2+C`, with the minimum of the four radii
and the minimum of the three stated decay rates. There is no missing
operator factor or physical-volume factor.
[Subtraction and assembly][global] · [Norm bounds][columns]

### 5. Covariance, locality, and the local extension

I checked the actual `Turned.flip`, `roll_zip`,
`roll_unzip`, `turn_summed`, `turn_lane`,
`turn_leap`, `pred_gauge`, and `gauge_gaps` bodies.
The predictor uses the same `k`, and the gauge on the fine field
is the coarse gauge composed with `S.ratio.parent`.
Absolute summability is supplied before moving the adjoint action
through the infinite sums. The covariance of `dGap` applies to
every free operand using its actual base-point map.
[Covariance bodies][covariance]

For locality I checked the full `RowNear` argument as well as
`travel_near`, `plotted_near`, `f_near`, and
`local_gaps`. The coefficient reads and incidence band are both
retained. Two kernel factors require radius \(2R\); the source's
single sufficient halo is
\[
3R+4+\operatorname{predReach}(S.\mathrm{patch}).
\]
The predictor stencil is included, and `w` is literally unchanged
during the locality comparison. This is equality of numerical reads;
it is not an additional support or integration estimate for activities.
[Locality bodies][locality]

The auxiliary logarithms satisfy the full halo equality only after
applying `represent`. With `X=max 1 A`, the exact local
constant is `C*X^2`, and the radius is `min s (r/X)`.
The inequality
\[
\operatorname{widen}(R,Xh,\tau)
\leq X\,\operatorname{widen}(R,h,\tau)
\]
pays the complete extension cost. Covariance restores the original
defects, with no regularity assumption on the indicators in the
original cutoff field. [Extension and local assembly][interior]

### 6. Exact scale exponents and final energy payment

I checked all of `FLUCTUATIONS/Scales.lean` and the relevant
`Work.E09.Scales` proofs. At fixed source parameters,
`largeT^2/fiery` is bounded by the negative power with exponent
\[
-\frac{49}{100}-\frac{49}{100}+\frac12=-\frac{48}{100}.
\]
The integer cutoff is `radiusB/100000`. The sufficient logarithmic
threshold in `tail_delay` gives the exact bound by
`betaF⁻¹`; division by `fiery` leaves the power
`betaF^(-(1/2))`. Both square terms and the separate exponential
tail are retained in `radius_stitch_errors`.
[Scale proofs][scales] · [Shift and power proofs][e09scales]

I checked `lower_cost`, `delayed`, `patch_unique`, and
the complete `bare` assembly. There are two linear channels and
two quadratic channels each carrying \(1/2\), so the source loss is
exactly
\[
2ACthe+A^2Ct^2e.
\]
The argument of `vision`, `workL`, and `workD` is
`temp x`; the bounding scale is the different quantity
`fiery G x L`. The corrected note now retains both explicitly.

The actual unhit set is `Y.outs x \ Y.hit U Q V x`.
The count uses its inclusion in `Y.outs x` and the supplied
`Payments.ours` receipt. Dividing the total loss by the positive
`fiery^2` leaves exactly the two terms displayed in (32).
Their common cutoff tail precedes all admissible physical periods,
forests, stores, fields and tag choices. The sufficient halo and
chart-radius thresholds are intersected with that same tail.
The final conclusion retains `Funds`, `SliceSet`, `Plot`,
and `100*(1+radiusB x) ≤ c.val`.
[Energy assembly][bare] · [Exact interfaces][energy] · [Serving order][seeds]

## Clarifications applied with the author's agreement

1. §5 now explicitly declares the source-local `P : Patch`,
   `K : KernelChoices`, `P.Branches K G`, and the equalities
   identifying the patch and kernel of `S`.
2. Equation (24) now writes the complete `turnData` base-point map
   `fun j : Twin c => j.1.1`.
3. §7.3 now states that `represent a, represent b` agree with
   `U',V'`; the group-valued fields are not confused with their
   logarithms.
4. Equation (31) now retains every actual `workL/workD` argument,
   including `till x`, `temp x`, the original predictor and the
   tested plaquette. The distinct `fiery` norm scale is explicit.

The source files, constants, source registry and compiler targets
were unchanged. Subsequent changes to the derivation require updating
this hash-bound acceptance.

## Remaining boundary

The concrete gauge's analytic records, the common all-period metric,
the `Deep` and `Attached` producers, the full `Towers.Roll`
construction, the minimizing-frame branch producer and `Push.prices`
are consumed at their stated source interfaces. This review does not
derive those transitive producers.

The `Stitches` producer in E08, the full E04 maximum producer,
and `Work.E01.answer` remain outside this derivation. The separate
large-field packet and repeated-logarithm units have their own bounded
reviews. This note supplies the local analytic and scale calculation
inside `bare`; it does not itself establish the full construction,
infrared uniqueness, a mass gap, or a supersymmetric extension.

[defs]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Defs.lean
[rows]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pressure/Rows.lean
[charts]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Charts.lean
[slots]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Slots.lean
[e03]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Work/E03.lean
[kernel]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Kernel.lean
[prediction]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Prediction.lean
[linear]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Linear.lean
[global]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Global.lean
[columns]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Work/E07/Columns.lean
[covariance]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Covariance.lean
[locality]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Locality.lean
[interior]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Interior.lean
[scales]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Scales.lean
[e09scales]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Work/E09/Scales.lean
[bare]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/FLUCTUATIONS/Bare.lean
[energy]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Bid/Energy.lean
[seeds]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pressure/Seeds.lean

