import TargetThinGluino.Decay
import TargetThinGluino.TameInsertion
import TargetThinNull.Density

/-! A deletion is made inside the joint auxiliary Gaussian. Gauge integration takes place only after the signed sum over all placements of the erased coordinate. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinNull

def bySlot (P W : Stencil N) (j : Component N) : Observable N :=
  project fun U => product (atField P U) * erase j (atField W U)

def correction (i : Component N) (P W : Stencil N) : Observable N :=
  project fun U => corrected (charge N) (dirac U) i (atField P U) * product (atField W U)

def survivor (i : Component N) (P W : Stencil N) : Observable N :=
  project fun U => parity (atField P U) •
    (product (atField P U) * hit (contact (charge N) (dirac U)) i (atField W U))

theorem integral_survivor (hc : IsCutoff c) (i : Component N) (P W : Stencil N) :
    latticeIntegral β c (correction i P W) = latticeIntegral β c (survivor i P W) :=
  lattice_word hc (fun _ => i) (atField P) (atField W)

theorem slot_tame {P W : Stencil N}
    (hP : ∀ u ∈ P, Tame u) (hW : ∀ u ∈ W, Tame u) (j : Component N) :
    Tame (bySlot P W j) :=
  (Tame.mul (tame_stencil P hP).1 ((tame_stencil W hW).2 j)).map (foldAux (charge N))

theorem correction_tame {P W : Stencil N}
    (hP : ∀ u ∈ P, Tame u) (hW : ∀ u ∈ W, Tame u) (i : Component N) :
    Tame (correction i P W) :=
  (Tame.mul (tame_corrected i P hP) (tame_stencil W hW).1).map (foldAux (charge N))

theorem slots (i : Component N) (P W : Stencil N) (U : Links N) :
    density β c (survivor i P W) U = parity (atField P U) *
      ∑ j, contact (charge N) (dirac U) i j * density β c (bySlot P W j) U := by
  simp only [density, survivor, bySlot, project, hit, row, Finset.mul_sum,
    mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem far_zero (W : Stencil N) (U : Links N) (j : Component N)
    (h : ∀ u ∈ W, u U j = 0) : erase j (atField W U) = 0 := by
  induction W with
  | nil => rfl
  | cons u W ih =>
    change u U j • _ - letter (u U) * erase j (atField W U) = _
    rw [h u List.mem_cons_self, zero_smul,
      ih (fun r hr => h r (List.mem_cons_of_mem _ hr)), mul_zero, sub_zero]

end
end TargetThinGluino

#print axioms TargetThinGluino.bySlot
#print axioms TargetThinGluino.correction
#print axioms TargetThinGluino.survivor
#print axioms TargetThinGluino.integral_survivor
#print axioms TargetThinGluino.slot_tame
#print axioms TargetThinGluino.correction_tame
#print axioms TargetThinGluino.slots
#print axioms TargetThinGluino.far_zero
