import TargetThinPolynomials.Bilinear

/-! The actual forward corner and the four-corner clover have the same bound. All three colors refer to the same field. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
open TargetThinAnnihilator
variable {A A' : Observable N} {q q' : ℕ} {B B' : ℝ}
open TargetReconstruction BareReading
open TargetBareClover
theorem three (x : Lattice N) (α : Fin 4) (z : Fin 3 → GaugeField (N*2) → ℂ)
    (h : ∀ a U, ‖z a U‖ ≤ 1) :
    costs 1 3 (fun U => ∑ a : Fin 3, z a U • gluino (x,α,a)) := by
  let V : Fin 3 → Observable N := fun a U => z a U • gluino (x,α,a)
  have hV (a : Fin 3) : costs 1 1 (V a) := by
    have ht := (one_letter (x,α,a)).weight (z a) (h a)
    rw [one_mul] at ht
    exact ht
  have hs := costs.sum Finset.univ V (fun _ => 1) (fun a _ => hV a)
  have he : (∑ a, V a) = (fun U => ∑ a : Fin 3, z a U • gluino (x,α,a)) := by
    funext U
    rw [Finset.sum_apply]
  rw [he, show (∑ _ : Fin 3, (1:ℝ)) = 3 by norm_num] at hs
  exact hs

theorem strength_price (x : Lattice N) (i j α : Fin 4) :
    costs 1 3 (fun U => latticeField x U (.strength i j α)) := by
  have h := three x α (fun a U => signal a (face (seenLinks x U) i j true true))
    (fun _ _ => signal_le _ _)
  simp only [literal_colour] at h
  exact h

theorem clover_price (x : Lattice N) (i j α : Fin 4) :
    costs 1 3 (fun U => bareField x U (strength i j α)) := by
  simp only [strength_on_site]
  exact three x α (fun a U => clover (seenLinks x U) i j a) (fun _ _ => clover_le _ _ _ _)

def tariff : Paper.Field → ℝ
  | .bilinear _ => 12
  | .strength _ _ _ => 3

theorem original (x : Lattice N) (l : Paper.Field) :
    costs 2 (tariff l) (fun U => latticeField x U l) := by
  cases l with
  | bilinear b => exact bilinear_price x b
  | strength i j α => exact (strength_price x i j α).weaken (by decide) le_rfl

theorem centered (x : Lattice N) (l : Paper.Field) :
    costs 2 (tariff l) (fun U => bareField x U (TargetBareClover.centered l)) := by
  cases l with
  | bilinear b =>
    simp only [TargetBareClover.centered, exact_bilinear]
    exact bilinear_price x b
  | strength i j α => exact (clover_price x i j α).weaken (by decide) le_rfl

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.three
#print axioms TargetThinPolynomials.strength_price
#print axioms TargetThinPolynomials.clover_price
#print axioms TargetThinPolynomials.tariff
#print axioms TargetThinPolynomials.original
#print axioms TargetThinPolynomials.centered
