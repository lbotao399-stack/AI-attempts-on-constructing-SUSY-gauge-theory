import TargetThinNull.Density

/-! The full ordered word, including the turned part of every wrapped slot, is tame at each cutoff. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

theorem constant_multiple {k : ℕ+} {A : Observable k} (z : ℂ) (h : Tame A) :
    Tame (z • A) :=
  Tame.smul (c := fun _ => z) measurable_const ⟨‖z‖, fun _ => le_rfl⟩ h

theorem insert_tame (X : RawArray p N Z) (m n : ℕ) (w : Word X.R) :
    Tame (insertion X m n w) := by
  induction w with
  | nil => exact tame_const _
  | cons e w ih =>
    unfold insertion
    simp only [List.map_cons,List.prod_cons]
    apply Tame.mul _ ih
    apply Tame.sum
    intro x _
    apply constant_multiple
    apply Tame.add
    · apply constant_multiple
      exact X.tame _ _ _ _
    · apply constant_multiple
      exact X.tame _ _ _ _

end
end TargetThinNull

#print axioms TargetThinNull.constant_multiple
#print axioms TargetThinNull.insert_tame
