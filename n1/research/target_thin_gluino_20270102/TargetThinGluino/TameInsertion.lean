import TargetThinGluino.Moving
import TargetThinGluino.Functional
import TargetThinGluino.Contraction

/-! All coefficients are evaluated before the common integration. Matrix multiplication in the contact uses the full order of its two factors. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

theorem tame_dirac_row (i : Component N) (f : Component N → Links N → Joint N)
    (h : ∀ j, Tame (f j)) :
    Tame (fun U => row (dirac U) (fun j => f j U) i) :=
  Tame.sum Finset.univ (f := fun j U => dirac U i j • f j U)
    (fun j => Tame.smul (dirac_measurable i j) ⟨1, fun U => dirac_entry U i j⟩ (h j))

theorem tame_contact (i : Component N) (w : Stencil N) (h : ∀ u ∈ w, Tame u) :
    Tame (fun U => hit (contact (charge N) (dirac U)) i (atField w U)) := by
  let f : Component N → Links N → Joint N :=
    fun j U => row (-charge N) (fun r => erase r (atField w U)) j
  have hf : ∀ j, Tame (f j) := fun j =>
    Tame.sum Finset.univ (f := fun r U => (-charge N) j r • erase r (atField w U))
      (fun r => Tame.smul measurable_const ⟨_, fun _ => le_rfl⟩ ((tame_stencil w h).2 r))
  have e (U : Links N) : hit (contact (charge N) (dirac U)) i (atField w U) =
      f i U - row (dirac U) (fun j => f j U) i := by
    rw [hit, contact, row_mul]
    change row (1 - dirac U) (fun j => f j U) i = _
    simp only [row, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [← row, row_one]
  simp_rw [e]
  exact tame_sub (hf i) (tame_dirac_row i f hf)

theorem tame_corrected (i : Component N) (w : Stencil N) (h : ∀ u ∈ w, Tame u) :
    Tame (fun U => corrected (charge N) (dirac U) i (atField w U)) :=
  tame_sub (Tame.mul (tame_dirac_row i (fun j _ => X j) fun _ => tame_const _)
    (tame_stencil w h).1) (tame_contact i w h)

theorem tame_insert (i : Component N) (w : Stencil N) (h : ∀ u ∈ w, Tame u) :
    Tame (insert (fun _ => i) (atField w)) :=
  (tame_corrected i w h).map (foldAux (charge N))

end
end TargetThinGluino

#print axioms TargetThinGluino.tame_dirac_row
#print axioms TargetThinGluino.tame_contact
#print axioms TargetThinGluino.tame_corrected
#print axioms TargetThinGluino.tame_insert
