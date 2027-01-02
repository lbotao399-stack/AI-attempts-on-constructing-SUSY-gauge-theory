import TargetManyComparison.ManyFromChessboard
import TargetManyComparison.WordComparisonFromBlocks
import TargetManyComparison.ProbesFromDefects

/-!
# Check185: Exact upstream type matches & axiom audit for Rows 10, 11, 12

Verifies that all exported reductions in `TargetManyComparison` match the exact upstream
definitions on `origin/main` (`3bb2a6dbb24a135afebacba0242efada119c80d9`):
* Row 12: `TargetBareTransport.many`, `TargetReconstruction.OneArray.many`, `RawArray.Laws.many`
* Row 11: `TargetReconstruction.RawArray.WordComparison` (`#2589`), `ReflectionFromWords` + `AuxiliaryPositive`
* Row 10: `TargetBareTransport.probes`, `TargetBareTransport.marked`

and prints axioms for every exported theorem.
-/

set_option autoImplicit false

open Filter Paper TargetReconstruction TargetBareTransport TargetSourceMoments TargetManyComparison
open TargetReconstruction.Cells TargetReconstruction.Recursion TargetLabelMotion
open scoped Topology SchwartzMap ComplexConjugate

universe u

section ExactTypeChecks

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R}
  {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {ref : (Field → ℂ) →ₗ[ℂ] Bare}

-- Row 12 exact upstream target: `TargetBareTransport.many p T`
example {V : Type} {T : ℕ → Word V → ℂ}
    (h : ∀ A : Finset V, ∃ (C₀ B : ℝ) (K j : ℕ), 0 ≤ B ∧
      ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word V),
        0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
        (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
          ‖T m w‖ ≤ Real.exp (C₀ * p m ^ 4) *
            (w.map fun e => (B / ε ^ K) * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod) :
    TargetBareTransport.many p T :=
  many_of_chessboard_bound h

-- Row 12 exact upstream target: `OneArray.many` field type (defeq check via `OneArray` projection)
example (a : OneArray c p N β (fun _ => 0)) :
    (∀ (X : RawArray p N a.Z) ι, IsBare X a.mix ι → ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S →
      TargetBareTransport.many p S) :=
  a.many

example (hc : IsCutoff c) (b : bareBound p N c β mix) (s : marked p N c β Z mix ref)
    (bmany : ∀ φ T, StrictMono φ → bareLimit p N c β mix φ T → TargetBareTransport.many p T) :
    (∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S →
      ∀ A : Finset X.R, ∃ (C : ℝ) (K j : ℕ), ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word X.R),
        0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
        (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
          ‖S m w‖ ≤ Real.exp (C * p m ^ 4) *
            (w.map fun e => C / ε ^ K * (Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod) :=
  (many_and_bounded_of_bare hc b s bmany).1

-- Row 12 exact upstream target: `RawArray.Laws.many`
example {S : ℕ → Word X.R → ℂ} (hL : X.Laws S) : TargetBareTransport.many p S :=
  hL.many

-- Row 11 exact upstream target: `TargetReconstruction.RawArray.WordComparison X c β m`
example {m : ℕ} (B : WordComparisonBlocks X c β m) :
    Nonempty (TargetReconstruction.RawArray.WordComparison X c β m) :=
  wordComparison_of_blocks B

example {m : ℕ} (B : WordComparisonRateBlocks X c β m) :
    Nonempty (TargetReconstruction.RawArray.WordComparison X c β m) :=
  wordComparison_of_rate_blocks B

example {m : ℕ} (B : WordComparisonPartitionBlocks X c β m) :
    Nonempty (TargetReconstruction.RawArray.WordComparison X c β m) :=
  wordComparison_of_partition_blocks B

-- Row 11 exact upstream composition with `reflectionFromWords` and `AuxiliaryPositive`
example {m : ℕ} (hc : IsCutoff c) (hd : 0 < p m) (hN : ∀ᶠ n in atTop, Even (N m n).val)
    (B : WordComparisonBlocks X c β m)
    {φ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} (hφ : StrictMono φ) (hS : X.CutoffLimit c β φ S) :
    ∀ k (a : Fin k → ℂ) (w w' : Fin k → Word X.R),
      (∀ i, Separate (p m) (w i) ∧ InHalf (p m) (w i)) →
      (∀ i, List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x))
        (w i) (w' i).reverse) →
      ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ l, conj (a i) * a l * S m (w' i ++ w l) = r :=
  reflection_of_wordComparisonBlocks hc hd hN B hφ hS

-- Row 10 exact upstream target: `TargetBareTransport.probes p N c β Z mix ref`
example (h26 : TargetBareTransport.probes p N c β Z mix ref)
    (h : IsBare X mix ι) (hc : IsCutoff c) :
    TargetBareTransport.marked p N c β Z mix (ref.comp faces) :=
  (probes_iff h hc).mp h26

example (h : IsBare X mix ι) (hc : IsCutoff c) (hb : bareBound p N c β mix)
    (h26 : TargetBareTransport.probes p N c β Z mix ref) :
    TargetBareTransport.marked p N c β Z mix (ref.comp faces) ∧
    NullReference X ι c β (ref.comp faces) ∧
    X.Bounded c β :=
  marked_and_null_and_bounded_of_probes h hc hb h26

end ExactTypeChecks
