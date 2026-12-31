import TargetReconstruction.Statements.Remaining
import TargetReconstruction.BoundaryValues.Tensor

/-!
# The clause `bounded` from bounds on products, with a constant for each period

`RemainingInputs` asks for the clause `bounded` of `LatticeLimit`: for target labels at decreasing times, on each compact set, **one** constant and one order of seminorms for all long periods and **all** test functions of
`k` positions. `RootFromProducts` replaces this clause by `ProductBounds`:

> Only products `u_0 ⊗ … ⊗ u_{k-1}` with supports in `D 0, …, D (k-1)` are tested. The orders of the seminorms do not depend on the period. **The constant may depend on the period.**

**`ProductBounds` is weaker than `bounded`, and it is still an ESTIMATE that nobody has proved in Lean.** This file changes what is asked in one clause. It finishes no step of the paper, and nothing is proved in it.

| name | kind | says |
|---|---|---|
| `ProductBounds` | estimate (Steps 14-16) | see above. With the definitions unfolded it is `ProductEstimates` of #2358 at the spacing `p m / N m n` |
| `ArrayCore` | list | the clauses of `RemainingArray` without `words` and `bounded` |
| `ArrayCore.Products` | estimates | the clause `words` as it is, and `ProductBounds` |
| `RootFromProducts` | conditional | the root for `RemainingInputs` with `bounded` replaced in this way |

**Why it asks no more than `RemainingInputs`.** On a compact set the seminorms of a product of functions are bounded by products of seminorms of the factors. So `bounded` gives `ProductBounds`, with a constant that does not even depend on the period.

**Source** (*paper*). Schedule products §1 tests each position with `D + 1` derivatives; `D` depends on the number and the dimensions of the labels, not on the period. The bound is Products (6), (9) and Schedule limits §2 (1); its constant may
depend on the period. These notes use the lattice of the schedule. For the lattice of `Paper.Target`, packet 211, §4, has this form for the target labels; it is conditional on the cutoff product estimate named there.

**No circle.** That bounds of this form suffice is a theorem of #2321 and #2358 (Guo): `lattice_of_products` gives `LatticeLimit` from `ProductEstimates`, the limits on products, and `Euclidean` for the limit functions. So the proof of
`Euclidean` must not use `bounded`. It does not: `limitsFromBounds` uses `words` and the laws; the right angles come from `rightAnglesFromPeriods`, the forward cone from `coneFromFlux`, and all rotations from `rotationFromStress`.
In turn, a proof of `ProductBounds` must use neither `Euclidean`, nor the cone, nor the right angles of the limit.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Set Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}

/-! ## The bound -/

/-- **ESTIMATE (Steps 14-16), not proved.** The correlations of the target on products of test functions with supports in `D 0, …, D (k-1)`, at decreasing times. The orders `s` do not depend on the period, the constant `B` may. With the definitions unfolded this is `ProductEstimates` of #2358 (Guo). -/
def ProductBounds (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Matrix Field Field ℂ) : Prop :=
  ∀ k (l : Fin k → Field) (D : Fin k → Set Space), (∀ i, IsCompact (D i)) → {y | ∀ i, y i ∈ D i} ⊆ ordered k → ∃ s : Fin k → Finset (ℕ × ℕ), ∀ᶠ m in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
    ∀ u : Fin k → 𝓢(Space, ℂ), (∀ i, tsupport (u i) ⊆ D i) →
      ‖latticeCorrelation (N := N m n) (p m / N m n) (β m n) c (Z m n) l (Boundary.tensor u)‖ ≤ B * ∏ i, (s i).sup (schwartzSeminormFamily ℂ Space ℂ) (u i)

/-! ## The list -/

/-- The clauses of `RemainingArray` without `words` and `bounded`. The others are unchanged; their sources stand in `Statements/Remaining.lean`. -/
structure ArrayCore (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (e : ℕ → ℝ) where
  Z : ℕ → ℕ → Matrix Field Field ℂ
  mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare
  ref : (Field → ℂ) →ₗ[ℂ] Bare
  blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0
  antisymmetric : ∀ m n ρ σ α k, Z m n (.strength ρ σ α) k = -Z m n (.strength σ ρ α) k
  turns : ∀ m n A B, RightAngle A B → CommutesAt A B (mix m n)
  equivariant : Equivariant ref
  null : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → NullReference X ι c β ref
  comparison : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ m, Nonempty (X.Comparison c β m)
  many : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S →
    ∀ A : Finset X.R, ∃ (C : ℝ) (K j : ℕ), ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word X.R), 0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
      (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
        ‖S m w‖ ≤ Real.exp (C * p m ^ 4) * (w.map fun e => C / ε ^ K * (Finset.range (j+1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod
  energy : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ φ ψ S W, StrictMono φ → StrictMono ψ → X.CutoffLimit c β φ S → PeriodLimit ψ S W →
    ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧ Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) ∧ (ℓ ≤ 0 → Nonempty (LimitData X W))

variable {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}

/-- **ESTIMATE, not proved.** The clause `words` as it is, and `ProductBounds` in place of `bounded`. -/
def ArrayCore.Products (a : ArrayCore c p N β e) : Prop :=
  (∀ (X : RawArray p N a.Z) ι, IsBare X a.mix ι → X.Bounded c β) ∧ ProductBounds c p N β a.Z

/-- `RemainingInputs` with the bounds `Q` in place of `words` and `bounded`. The array is asked along thinner cutoffs `t` and periods `v`, as in the weaker form of `RemainingInputs`; neither may depend on a word. -/
structure CoreInputs (Q : ∀ {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}, ArrayCore c p N β e → Prop) where
  P : Energy.Partitions
  even : ∀ i, ∀ᶠ n in atTop, Even (P.n i n).val
  estimates : P.Estimates
  arrays : ∀ c q : ℕ → ℕ, StrictMono c → StrictMono q → ∀ᵐ δ : ℝ ∂volume.restrict P.model.window, ∀ s : ℕ → ℕ, StrictMono s → ∀ (H r e : ℕ → ℝ) (B : ℝ),
    (∀ m, P.model.At δ (q (s m)) c (H m) (r m) (e m)) → (∀ m, H m ≤ B) →
      ∃ t v : ℕ → ℕ, StrictMono t ∧ StrictMono v ∧
        ∃ a : ArrayCore P.c (fun m => P.p (q (s (v m)))) (fun m n => P.n (q (s (v m))) (c (t n))) (fun m n => (P.b (q (s (v m))) (c (t n)) δ).re) (fun m => e (v m)), Q a

/-- **The root with `words` and `ProductBounds`.** Conditional. -/
def RootFromProducts : Prop := AuxiliaryPositive → Nonempty (CoreInputs fun a => a.Products) → Paper.SuperYangMills

end
end TargetReconstruction
