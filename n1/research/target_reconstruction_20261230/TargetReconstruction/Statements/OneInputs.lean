import TargetReconstruction.Statements.EnergyFamily
import TargetReconstruction.Statements.ComparedWords

/-!
# The one list for the target (Lean 4.32)

`OneInputs` joins two changes of the list that were made in separate pull requests:

* (a) `FamilyInputs` (#2627): the clauses on the partition functions for a sequence of schedules;
* (b) `RawArray.WordComparison` (#2589) in place of `RawArray.Comparison`: one auxiliary observable for each whole word.

`RootFromOne` has no other premise: the exact half of Step 5, `AuxiliaryPositive`, is proved (#2573, #2581). It is conditional: **no clause below is proved for the lattice of the target**, and no step of the thirty is finished by it. This file has definitions only.

Kinds. *choice*: data or a normalization. *estimate*: a bound uniform in the cutoff or the period, not proved. *Ward*: a law for the flux of a current in the limit, not proved. *exact*: holds at each cutoff and passes to the limit; not proved here for the data of the list. The last column compares with `RealInputs` (#2586).

| clause | in words | kind | source on paper | against `RealInputs` |
|---|---|---|---|---|
| `P` with its functions `u`, `b`, `even` | cutoff function, periods, sites, bare coupling, for each schedule | choice | `overlap_schedule_limits_dec26.md` §§1, 3; `energy.md` Lemma 1.1 (#2574) | `same` weaker: the second reading of a lattice belongs to the next schedule |
| `estimates.size` | both partition functions at most `exp (M V)` on one complex disk | estimate | First boxes (1); Vacuum energy, Lemma 1 (b) | the same, with one `M` for all schedules |
| `estimates.twist` | `Z_P ≤ Z_A` in the limit of the cutoff | estimate | Vacuum energy, Lemma 2 | the same, for each schedule |
| `estimates.floor` | one coupling where `Z_P` is not too small | estimate | Vacuum energy, Lemma 3 with Division periods (2); comment 8255780118 on #2574 | the same, with one `A` for all schedules |
| `estimates.rate`, `weak` | slope of the bare coupling; it goes to zero | estimate | Occupied trajectory (4)–(6) | `rate`: one `c`, `D` for all schedules; `weak`: schedule `0` |
| `estimates.shift` | one step of the scale is a bounded shift | estimate | Vacuum energy (15), (16); `energy.md` Lemma 1.1 | weaker: from one schedule to the next |
| `estimates.sign` | the vacuum energy is not negative where the deficit is bounded | estimate | Vacuum energy, Lemma 7 | the same, for each schedule |
| `Z`, `blocks`, `antisymmetric`, `mix`, `turns`, `ref`, `equivariant` | mixing matrices of finite depth and the reference fields | choice | Schedule reflection §5; packet 211, forward face §§1–4 | the same |
| `null` | the target field minus its exactly turning polynomial vanishes in each limit | estimate | packet 211, forward face §§3, 4; packet 224 | the same |
| `comparison` | a reflected word on the target lattice against ONE auxiliary observable for the word | estimate | Schedule reflection §1 (1); packets 155, 175, 213 | **weaker** (`WordsFromFields`): no product form, the depth may depend on the family of words |
| `many` | many separated fields | estimate | Schedule operators, Proposition 1 (11) | the same |
| `energy` | the partition functions give the energy density of the limit; if it is not positive, the laws of the limit `LimitData`, see the next table | estimate | Vacuum energy (13); Schedule symmetry §6 | the same |
| `words` (first half of `Products`) | each word is bounded in the cutoff at a fixed period | estimate | Schedule limits §1, §4 (9) | the same |
| `ProductBounds` (second half) | target labels on products of tests, one order of the seminorms | estimate | Schedule products §1, (6), (9); Schedule limits §2 (1) | the same |

The fields of `LimitData` (#2395), unchanged:

| clause | kind | source on paper |
|---|---|---|
| `onto`, `star`, `label`, `finite`, `variation.mean` | choice | second table in the header of `OpenInputs.lean` |
| `kernel`, `rot`, `faithful`, `limit`, `labels` | statements about `W`, not estimates; `faithful` needs fields that do not vanish | the same table |
| `approximated` | estimate | Schedule generation, Theorem 2 (a) |
| `momentum` | Ward | Older fields, Corollary 3 (14) |
| `algebra` | Ward | Higher action, Theorem 3 (15) |
| `variation.antisymmetric`, `variation.spin` | Ward | Supercharge algebra, Theorems 2 (17), 5 |
| `laws.conserved`, `upper`, `lower`, `w_ne` | Ward | Both deletions (7); Supercharge algebra, Lemma 2, §3 |
| `laws.derivative` | exact | Schedule symmetry, Theorem 2, after (5) |
| `flux.flux` | Ward | Schedule symmetry, Theorem 1 (2) |
| `flux.vacuum` | estimate; on paper it follows from the clause `energy`, since it is asked only where the energy density is not positive | Vacuum energy (13), Theorem 1 |
| `interaction` | estimate; the argument on paper is conditional | packets 155–157, 172 |

**The derivative at finite cutoff is no clause.** `TargetProductBridge.BareReducedLimitData.toLimitData` of Guo (#2534) supplies `laws.derivative` from an exact centred difference of the mixed bare fields at each late period and cutoff. That identity is a condition on the mixing matrix `mix` which does not follow from `laws.derivative`, a statement about the limit only, so as a clause it would ask for something new.

**`MarkedOrders` is not used.** It is equivalent to `ProductBounds` (`productBounds_iff_markedOrders` of #2534), not weaker, and the equivalence needs the centred rows `CenteredRows` of the periods, a further choice. `ProductBounds` stays, so `CenteredRows` is not asked for.

**What each clause ranges over.**

* All schedules `l`: `same`, `size`, `twist`, `floor`, `rate`, `shift`, `sign` and the formulas for `F`, `FP`. `sites`, `even`, `weak` and `arrays` concern the schedule `0`, the one of the theory.
* All first subsequences `c` (cutoffs) and `q` (periods): `arrays`, and `sign` for `c`. The thinning `z` of the cutoffs is chosen before `δ`; `t` and `v` after `δ` and `s`.
* All arrays `X` with an embedding `ι` of the bare fields: `null`, `comparison`, `many`, `energy`, `words`.
* All limits: `null` and `many` for every limit of the cutoffs; `energy` with `LimitData` for every limit of the cutoffs and then of the periods, and there only if the energy density is not positive.

**One set of subsequences.** `comparison`, `null`, `many`, `energy` and `Products` are clauses of ONE `OneArray`, at the periods `q (s (v m))` and the cutoffs `c (z (t n))`, the schedule `0` and the coupling of one `δ`. These are the subsequences along which `arrays` gives the energy densities `e m`. Nothing is asked along the subsequences before the thinning.

**No circle.** As in `EnergyFamily.lean`: a proof of `floor`, `rate`, `sign` or `arrays` must not use the selection, nor that the energy density is zero.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

/-- **`ArrayCore` with the comparison for whole words.** All other clauses are word for word those of `ArrayCore`. -/
structure OneArray (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (e : ℕ → ℝ) where
  Z : ℕ → ℕ → Matrix Field Field ℂ
  mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare
  ref : (Field → ℂ) →ₗ[ℂ] Bare
  blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0
  antisymmetric : ∀ m n ρ σ α k, Z m n (.strength ρ σ α) k = -Z m n (.strength σ ρ α) k
  turns : ∀ m n A B, RightAngle A B → CommutesAt A B (mix m n)
  equivariant : Equivariant ref
  /-- **ESTIMATE, not proved.** -/
  null : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → NullReference X ι c β ref
  /-- **ESTIMATE, not proved**, for whole words (#2589). -/
  comparison : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ m, Nonempty (X.WordComparison c β m)
  /-- **ESTIMATE, not proved.** -/
  many : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S →
    ∀ A : Finset X.R, ∃ (C : ℝ) (K j : ℕ), ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word X.R), 0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
      (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
        ‖S m w‖ ≤ Real.exp (C * p m ^ 4) * (w.map fun e => C / ε ^ K * (Finset.range (j+1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod
  /-- **ESTIMATE, not proved**, and the laws of the limit where the energy density is not positive. -/
  energy : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ φ ψ S W, StrictMono φ → StrictMono ψ → X.CutoffLimit c β φ S → PeriodLimit ψ S W →
    ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧ Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) ∧ (ℓ ≤ 0 → Nonempty (LimitData X W))

/-- **ESTIMATES, not proved.** `ArrayCore.Products` for `OneArray`: each word is bounded in the cutoff, and products of target labels are bounded with one order of the seminorms. -/
def OneArray.Products {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ} (a : OneArray c p N β e) : Prop :=
  (∀ (X : RawArray p N a.Z) ι, IsBare X a.mix ι → X.Bounded c β) ∧ ProductBounds c p N β a.Z

/-- **The one list.** `FamilyInputs` with `OneArray` in place of `ArrayCore`. -/
structure OneInputs (Q : ∀ {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}, OneArray c p N β e → Prop) where
  P : Energy.Schedules
  even : ∀ i, ∀ᶠ n in atTop, Even (P.n 0 i n).val
  estimates : P.Estimates
  /-- **NOT proved.** The construction of the fields for the schedule `0`. -/
  arrays : ∀ c q : ℕ → ℕ, StrictMono c → StrictMono q → ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ᵐ δ : ℝ ∂volume.restrict P.model.window,
    ∀ s : ℕ → ℕ, StrictMono s → ∀ (H r : ℕ → ℝ) (B : ℝ), (∀ m, P.model.Seen δ (q (s m)) (c ∘ z) (H m) (r m)) → (∀ m, H m ≤ B) →
      ∃ t v : ℕ → ℕ, StrictMono t ∧ StrictMono v ∧ ∃ e : ℕ → ℝ,
        (∀ m, Tendsto (fun n => P.model.en (q (s (v m))) (c (z (t n))) δ) atTop (𝓝 (e m))) ∧
        ∃ a : OneArray P.c (fun m => P.p (q (s (v m)))) (fun m n => P.n 0 (q (s (v m))) (c (z (t n)))) (fun m n => (P.b 0 (q (s (v m))) (c (z (t n))) δ).re) e, Q a

/-- **Closed: the one list asks no more than `FamilyInputs`.** By `FamilyAsksNoMore` it then asks no more than `RealInputs`. -/
def OneAsksNoMore : Prop :=
  ∀ I : FamilyInputs fun a => a.Products, ∃ J : OneInputs fun a => a.Products, J.P = I.P

/-- **The root from the one list.** Conditional. No other premise. -/
def RootFromOne : Prop := Nonempty (OneInputs fun a => a.Products) → Paper.SuperYangMills

end
end TargetReconstruction
