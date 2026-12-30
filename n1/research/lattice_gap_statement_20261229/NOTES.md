# The lattice mass gap theorem as a Lean statement

Status: **draft for review**. No estimate is proved here, no node is closed, and nothing is frozen.
Task [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Input main `54a0154a7`. Files: `LatticeGap/Fields.lean` (polynomials, lattice and classical values),
`Limit.lean` (`IsLatticeLimit`), `Final.lean` (`Final`, `Existence`, two variants), `Checks.lean` (lemmas
about the statement), `Sectors.lean`, `Nodes.lean`, `Root.lean` (the nodes, see [NODES.md](NODES.md)).

## 1. In plain words

`Final` says: there are finite lattices, bare couplings and renormalized lattice fields such that

1. the spacing goes to zero and the box goes to infinity in one fixed physical unit;
2. all correlation functions of all gauge invariant local lattice fields at time-ordered points
   converge, first in the spacing at a fixed box, then in the box;
3. the limits are averages of correlation functions of quantum field theories `T λ`. One lattice limit
   can be a mixture of several vacua, so `λ` labels the vacuum and `μ` is its probability;
4. for almost every `λ`, `T λ` is a local quantum field theory with one vacuum, its fields are not
   numbers, it has four supercharges that annihilate the vacuum, and it has a mass gap: every state
   orthogonal to the vacuum has energy at least `d > 0`, and its mass is at least `d`.

In AI terms: the lattice is a family of finite models indexed by resolution and context size. The
theorem is about the limit model. `IsLatticeLimit` is the claim that `T` is the limit of these models
and of nothing else, checked on every observable. `Existence` replaces item 4 by the 59 clauses of
`SYM`, and `GoT.gapOfTheory` gives `Existence → Final`.

`rot_dim` in `Wightman` keeps every field in a finite multiplet, a standard axiom that the first draft lacked.

A reader of `Final` needs `IsLatticeLimit` and `Good` (that is `Wightman`, `NoNumber`, `Charges`, `MassGap`), not
`SYM`. `Theory` has data that `Final` does not constrain (currents, anomaly coefficients); they are unused there.

## 2. The forms

| Form | Claims | Does not claim |
|---|---|---|
| `Final` (**proposed target**) | some sequence of lattices has the limit, almost every vacuum has a gap | a gap uniform in the vacuum, a unique limit, every coupling, "interacting" |
| `FinalMassless` | the same with gluino mass exactly 0 on each lattice | |
| `FinalAE` | the same for almost every coupling in an interval, along subsequences that may depend on the coupling | a gap uniform in the coupling |
| `FinalNonfree` (optional) | `Final`, and almost every vacuum is in none of three classes of free theories (§6) | that no set of free fields generates the theory |
| `Existence` | the limit exists and almost every vacuum satisfies `SYM` | that `SYM` holds in the mixture, or for a chosen vacuum |

`FinalMassless → Final` and `FinalAE → Final` are proved. A form with a single `T` and no probability
space is weaker than it looks: a statement about one `λ` can sit on a set of probability zero, where the
lattice says nothing. So the vacuum is quantified by "almost every". `Final.vacuum` extracts one actual vacuum with
one number `d`, which is what `COMPLETION.md` of `mass_gap_formal_20261227` asks ("a **single** m>0" for "an actual pure
sector"). That file also says that a gap for the mixture would need a common lower bound. We do not claim one. We recommend `Final`: it has the
physical content, and a sequence is enough for existence. `FinalAE` adds that the coupling need not be
tuned. The theory has one length scale, so a change of the coupling is expected to be a change of unit.

## 3. The six points, with sources

OA = `n1/research/overlap_adjoint_20261205`, at `54a0154a7`.

**Regulator.** U01 (`n1/research/mass_gap_u01_finite_input_20261228`) is reused without change: SU(2) links,
smooth collar weight, adjoint overlap operator, ordered Berezin integral, antiperiodic spin on all axes,
all index sectors, one undivided vacuum. OA Schedule limits §1: "The mass is zero at each depth and there
is no separate mass limit." Two findings:

* The D01 packets of 29 December (`mass_gap_d01_common_residual_trajectory_20261229`,
  `mass_gap_d01_vanishing_sea_mass_20261229`) use a residual mass `m > 0` with `m/a → 0`. They leave the
  comparison at exactly `m = 0` open. The type `ActualU1FiniteRegulator` has no mass, so it does not cover them.
  The general `expectation β m` of U01 does. `Trajectory` therefore carries `m`, with zero allowed.
* `ActualU1FiniteSourceRequest` has gluino rows only. A field without gluinos, such as `F²`, has
  degree 0 there and is the vacuum. So U01 cannot express all fields of the limit. `expect` is the same
  integral over the same denominator with gauge-dependent coefficients. `Checks.lean` proves that it agrees
  with U01 on rows.

**Limits.** Cutoff first at a fixed period, then the period, on common cutoffs: OA Schedule limits §1; OA
Antiperiodic common trajectory §1 (1). Equal sides. The unit is fixed by the common length `a N`. The bare
coupling obeys `β / log(1/a) → 3/π²`: OA Occupied running (4) and after. That note says its bound is weaker
than a bounded additive error, so we do not claim one. The limit is asked for each period, not uniformly in the period. If `β` drifted by an unbounded amount
the correlation length would go to 0 or infinity in the fixed unit, and items 3 and 4 of §1 should then fail; this
last remark is not proved. The running notes use thermal spin; the transfer to four antiperiodic axes is OA Antiperiodic
common trajectory §1, and to the common schedule OA Schedule common (1). For `m > 0`: `start.md` (1), (2) of the sea mass packet
and `limits.md` §1 of the common trajectory packet.

Convergence in the spacing is asked only for periods that are large enough for the given test functions. A first draft
asked it for all periods. That was wrong: near the edge of a small box two fields that are ordered in R⁴ touch across the
seam, and the correlation function diverges like a power of `1/a`. Both reviews found this independently.

**Lattice fields.** Labels are all gauge invariant classical polynomials in curvature, gluino and
covariant derivatives, without a field equation: OA Fields all dimensions §1, Lemma 1. On the lattice they are
clover curvature, gluino and centered covariant differences: there (4), Lemma 2. `Renormalization` is one linear map
per lattice, from labels to lattice polynomials of at most the same dimension, with coefficients
canonical up to `a^{-ε}`: OA Schedule products (1), (3); OA Schedule columns (7), (8). It cannot depend on the
test function, on the other fields, or on the gauge field. The mean value is subtracted on each lattice, so no
free constant is left. OA Schedule symmetry §1 centers the fields in the mixture in the same way.

**Mixture and vacuum.** OA Schedule sectors, Theorem 3: the limit is a direct integral over a
probability space, and almost every fibre has one vacuum. `vacuum_unique` in `Wightman` makes the
fibres pure. All of this needs that the **vacuum energy is zero**. The notes prove it only for almost every coupling in an
interval, along periods and cutoffs that may depend on the coupling: OA Vacuum energy zero, Theorem 1 (25); OA Schedule
symmetry, Proposition 1. "Some sequence" in `Final` and the subsequences in `FinalAE` fit this. `ξ ≠ 0` is proved on the
same choice: OA `@gap_application_dec27.md` §1 fixes profiles, scale ratio, a large reference coupling `x` and the small torus first,
then one coupling `x + δ` outside one null set, then the periods.

The lattice only gives averages over the vacua. `star` makes the average an expectation value on one algebra of labels.
`bounded` gives each field one energy bound in all vacua. For a given `σ` these two clauses and the averages fix almost every `T λ`,
up to a change of the probability space: expectation values are then bounded functions of `λ`; by clustering in a pure vacuum
products of them are limits of averages; and bounded complex functions are determined by their mixed moments, those with complex conjugates included. The conjugates are again
such correlation functions, by `star` with one `σ` for all vacua. This is an argument on paper, not a Lean lemma.
Without `bounded` it is false: two different distributions on the line can have the same moments. An earlier version of this
file claimed it without that clause, and the second Gemini review gave a counterexample.

**Tie to `T.field`.** Equality of numbers. The function `W` is holomorphic in the forward tube, its boundary value is
`⟨Ω, φ(x₁)⋯φ(x_k)Ω⟩` (`Continues`), and its values at `t = i x₄` for increasing `x₄` are the lattice limit
(`converges`). This is OA Schedule operators, Theorem 1 (2), Lemma 2 and §6 (26). `Checks/Tube.lean` proves that `W` is
unique in the tube, so its choice is not free.

**Nontrivial.** `NoNumber` is a clause of `Final`. For almost every vacuum it is an easy consequence of the proof of OA Schedule
sectors, Theorem 5, but no note states it (see `gap_of_theory_20261227/NOTES.md` §4). `null` bounds the number of labels whose field is lost by the number in
the free theory: OA Schedule field equations, Theorem 1; OA Schedule sectors, Theorem 5. So the six gluino bilinears
and the 24 fields of dimension 7/2 all survive. `cyclic` says that the fields generate the
Hilbert space, odd states included. "Interacting" is **not** a clause, see question 3.

**`null` uses only a dimension.** It compares the number of lost labels up to each dimension with the dimension of `freeNull`. It does not say which
labels are lost. So only the numbers in the table below matter, and they are those of the notes.

**Why `freeNull` keeps the commutators.** The fields in `freeNull` solve the linear equations, but `eval` uses the full covariant derivative
and curvature. This is intended. In radial gauge `A` is a linear function of `dA`, so each label is one polynomial in free fields, and a
commutator is its part with more fields: `[D₀,D₁]F₀₂ = F₀₁ × F₀₂` is a genuine label, and its square is a nonzero product of four free
photons. It must **not** count as null. The map from polynomials in all jets to polynomials in jets of
solutions is onto and respects the dimension, so the numbers are the same as with plain derivatives.
`check_free_rank.py` computes both ranks for every dimension up to 6, modulo a prime:

| dimension | 3 | 7/2 | 4 | 9/2 | 5 | 11/2 | 6 |
|---|---|---|---|---|---|---|---|
| labels | 6 | 24 | 85 | 196 | 460 | 960 | 2065 |
| not in `freeNull` | 6 | 24 | 69 | 156 | 318 | 636 | 1253 |

Both lines are Table 1 of OA Schedule field equations. This covers all dimensions of that table, not only those up to 4. The null space is
the one of Lemma 1 there. The question came from upstream's review of the first version; its example is in the script.

A remark on the index. The notes index fields by pairs of a polynomial and a derivative on the profile, and count null fields
there. We index by polynomials and let `ren` put a part on `∂^γ f`. The two counts agree after a
fixed linear change of the labels that respects the dimension. It uses OA Schedule field equations, Theorem 1, at every
dimension: the new fields of dimension `w` form a space of dimension `dim V_w - dim (free null fields)`, so a map from `V_w`
onto them exists. This step is ours.

## 4. Cheats, and what stops them

| Cheat | Stopped by |
|---|---|
| the free massive theory of `gap_of_theory_20261227/NOTES.md` §4 with an unrelated lattice sequence | `converges` with `continues`: its correlation functions would have to be the lattice limits. `mean_corr_unique`, `corr_unique` |
| lattice fields zero | `star`, reflection positivity and `NoNumber`. **Proved in Lean**: `not_zero`, `not_ren_zero` in `Checks/NotZero.lean` |
| lattice two-point functions that all go to zero | the same proof: `not_limit_zero` |
| a phase for each vacuum: `read l = c l • r`, so that all averages vanish | `star`. A Gemini review found this hole in the first draft and proved it in Lean: zero lattice fields would have "converged" to any massive theory |
| spacing does not go to zero | `a_lim` |
| fixed finite volume | `side_lim` |
| one finite lattice repeated | `a_lim`; `Trajectory.sites_unbounded`, `Trajectory.not_repeated` |
| the vacuum alone, or the zero theory | `null` and `NoNumber`; `null_strict`, `excited_of_good` |
| `T` from another vacuum, or a vacuum of probability zero | "almost every" in `Final` |
| the same averages from another family of vacua | `bounded` with `star` (§3, on paper) |
| `T` with another normalization of fields | allowed: `Renormalization` can absorb a constant. The unit of length is not free, since `f` is evaluated at the site positions |
| `T` that keeps only some fields, to hide a massless state | `null` for all dimensions |
| division by a vanishing vacuum integral | the case `k = 0` of `converges`: the correlation function of no fields must tend to 1; `Continues` at `k = 0` |

## 5. Questions for the physicist

1. Is a vanishing residual gluino mass acceptable in the target, or must it be exactly zero? All notes on `ξ ≠ 0` have mass zero.
   Our nodes keep the reference torus P exactly massless and let only the large box have the residual mass. Then the comparison of
   mass `m` with mass 0 at a fixed period is needed (#1628), with a separate renormalization at mass 0. It is conditional there.
2. `COMPLETION.md` asks for an "interacting" theory. `Final` does not say this; the lattice tie fixes which theory it is.
   `FinalNonfree` adds that almost every vacuum is in none of three classes of free theories (§6). Is this the statement you want?
3. The gap may depend on the vacuum. One vacuum with one gap is enough for `COMPLETION.md`. Is it enough for you?
4. Only local fields are tied to the lattice, not Wilson loops. Is that the intended state space?
5. The spatial boundary condition is antiperiodic for the gluino on all axes. It breaks supersymmetry in each finite box.
   Is this the accepted regulator for the final theorem?

## 6. The optional clause "not a generalized free theory"

`FinalNonfree` (`LatticeGap/Nonfree.lean`) is `Final` with `Nonfree (v.T l)` for almost every vacuum, so for the pure sectors and not only for
their mixture. It implies `Final`. The clause speaks about the six gluino bilinears (`T.dim 6`) and excludes:

| Class | Theories in which |
|---|---|
| `GaussFour` | the bilinears have zero connected four-point functions; for example they are themselves Gaussian fields |
| `MajoranaPair` | the two-point functions of the bilinears are those of **one** Gaussian Majorana field in the adjoint representation, with any mass spectrum and any mixing. Only this class is excluded by #1525 |
| `Canonical` | the two-point functions behave at short distance as `t^a (log t)^i`, `i ≥ 0`. By a paper argument this holds for Wick polynomials, with derivatives, in finitely many free fields |

- One class is not enough. The bilinears of a free gluino have a nonzero connected four-point function, and the determinant of #1525 says nothing
  about free fields of another kind.
- The clause should hold for the lattice limit because the mass bilinears behave as `1/(r⁶ log²(1/r))` and the axial current as `1/r⁶`. `LogRunning` states this,
  and Lean proves that it excludes the last two classes (by the value `-135/8`, times `(1/64)³` because one distance is `2r`).
- **Not excluded:** bilinears of two or more generalized free species with a continuous mass spectrum; composites with derivatives of such fields; Wick
  polynomials of degree three or more in such fields; bilinears of a bosonic multiplet; an adjoint gluino whose covariance is not `δ^{ab} S`; theories whose
  other fields are free. So the clause does not mean "interacting", and it does not say that no set of free fields generates the theory. We found no proof of that.
- The last condition of #1525, `det B = λ³`, is needed: `wickDefect_reflection` is a counterexample without it. For `B = ∧²S` it holds (`wedge_det`).

Node: `Programme.NonfreeSectors`, in two halves (`NODES.md` §2).

## 7. Reviews

| Review | By | Result | What was done |
|---|---|---|---|
| sources, first draft | Claude agent, not the author | accept with changes | supersymmetry clause in `Good`, "for large periods", texts |
| attack, first draft | Gemini 4 Carbon High | **reject**: the phase cheat (Lean proof), "for all periods", no `rot_dim` | `star`; "for large periods"; `rot_dim` |
| nodes, without `Xi/` | Claude agent, not the author | accept with changes: no false closed statement, no contradiction | premise `EnergyZero` in three more nodes; bounds only for large cutoffs |
| repaired statement and `Xi/` | Gemini 4 Carbon High | statement sound; **reject** of `Xi/`: a divergent contact term made `PairSaturation` false | mean value subtracted (`plus_contact` in Lean), P exactly massless, periodic spin on the cover of P, clause `bounded` |
| first pushed version | upstream (GPT), on the PR | five points | answered one by one in the PR text |
| `Nonfree`, `Wedge`, §6 | Gemini 4 Carbon High | accept with changes: `GaussFour` has no signs for odd fields (harmless in `FinalNonfree`), two gaps in the source of `RunningSectors` | scope of the clause stated in `Nonfree.lean`, gaps in `NODES.md` §2, longer list in §6 |
| statement with `bounded`, `Xi/`, `SECTORS.md`, `freeNull` | Gemini 4 Carbon High | accept with changes. `Final`, `IsLatticeLimit`, `Good` sound; `bounded` is Schedule sectors, Theorem 3 (a), and not too strong; `Disintegration`, `SectorExpansion`, `SectorContinuation` true with proofs on paper; ranks confirmed by an independent count. **Defect in `Xi/`**: P used the counterterms of A at mass `m`, so `PeriodicFunctional` was false on a trajectory with a residual mass | `Auxiliary.R0`, the renormalization at mass zero; three steps added in `SECTORS.md` |

The same Gemini review found these correct: the regulator and the Berezin order (`expect_rows` proved again by another route), the slope `3/π²`, the
powers of `a`, the map between lattice axes and coordinates, the order of Euclidean time, `freeNull` and the radial gauge, and the
values Lean gives to undefined expressions.

## 8. Sources

OA notes at `54a0154a7`, with blobs. `@` stands for `overlap_`.

| Note | Blob |
|---|---|
| `@antiperiodic_common_dec25.md` | `7b906167516995dad0b39bbe0d74309ae5ea4eb4` |
| `@schedule_common_dec26.md` | `c07cdcd69795530093b3566ba10ce8640ca61923` |
| `@schedule_limits_dec26.md` | `6cb1cb6755310124994ad9b99596bf95b2c66336` |
| `@schedule_products_dec26.md` | `6e9b4c707fe61b3e652d119cd70eb058fc749b41` |
| `@schedule_columns_dec26.md` | `0af3494e8e99bbc22130965f8848da43fbe0af50` |
| `@fields_all_dimensions_dec25.md` | `62a24320746e84e9a011578754baed6f9886bbbd` |
| `@occupied_running_dec24.md` | `52565373e8e22a80c3396679b6485691534042a8` |
| `@occupied_trajectory_dec24.md` | `861e6c03a5bd8857304e336f339076d1115f7b58` |
| `@schedule_field_equations_dec26.md` | `674823e519b703f01a1f50f78ac91f3258a65b38` |
| `@schedule_short_distance_dec26.md` | `405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2` |
| `@schedule_symmetry_dec26.md` | `3d37f7dc1b91786a7556e9a66f32785911267f97` |
| `@schedule_operators_dec26.md` | `5fdc4007b02847b5bae766d53876d553a19fee4e` |
| `@schedule_sectors_dec26.md` | `6796a9758621aeedf3eb7ae0f3dc992f681d19de` |
| `@gap_application_dec27.md` | `73c0755ff6ccb44c5aed0196ce2dcff814558b8f` |
| `@vacuum_energy_zero_dec26.md` | `d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a` |
