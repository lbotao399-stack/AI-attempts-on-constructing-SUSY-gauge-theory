import PairedWords.Shifts

/-! A change of the base site permutes the residue representatives, including independently reversed axes. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.ActualFiniteSU2OverlapU01 LatticeMove
variable {n m : ℕ} [NeZero n]
variable [NeZero m]

def orientedResidues (s : Direction) : Equiv.Perm (Ranges m) :=
  Equiv.piCongrRight fun ν => if s (ν+1) then Equiv.refl _ else Equiv.neg _

theorem oriented_cast (s : Direction) (j : Ranges m) (ν : Fin 4) :
    (steps s j ν : Fin m) = orientedResidues s j ν := by
  change _ = ((if s (ν+1) then Equiv.refl (Fin m) else Equiv.neg _) (j ν))
  unfold steps
  split <;> simp [cast_value]

def residuePerm (s : Direction) (v : Fin 4 → ℤ) : Equiv.Perm (Ranges m) :=
  let e := orientedResidues (m := m) s
  e.trans ((Equiv.addLeft (fun ν => (v ν : Fin m))).trans e.symm)

theorem residue_equation (s : Direction) (v : Fin 4 → ℤ) (j : Ranges m) (ν : Fin 4) :
    ((v + steps s j) ν : Fin m) = (steps s (residuePerm s v j) ν : Fin m) := by
  rw [Pi.add_apply,Int.cast_add,oriented_cast,oriented_cast]
  simp [residuePerm]

def PeriodicCell (m : ℕ) (F : Site n → ℂ) : Prop :=
  ∀ (d : Fin 4 → ℤ) (x : Site n), F (shiftSite (fun ν => m * d ν) x) = F x

theorem PeriodicCell.residue {F : Site n → ℂ} (h : PeriodicCell m F)
    (x : Site n) {u v : Fin 4 → ℤ} (hv : ∀ ν, (u ν : Fin m) = (v ν : Fin m)) :
    F (shiftSite u x) = F (shiftSite v x) := by
  obtain ⟨d,rfl⟩ := lift_difference hv
  rw [← shifts_comp,h d]

theorem PeriodicCell.same {F : Site n → ℂ} (h : PeriodicCell m F)
    (s : Direction) (x y : Site n) :
    cellMean (fun j : Ranges m => F (shiftSite (steps s j) x)) =
      cellMean (fun j : Ranges m => F (shiftSite (steps s j) y)) := by
  obtain ⟨v,rfl⟩ := shifts_cover x y
  rw [← mean_equiv (residuePerm s v)]
  refine mean_congr fun j => ?_
  rw [shifts_comp]
  exact (h.residue x (residue_equation s v j)).symm

#print axioms PairedWords.orientedResidues
#print axioms PairedWords.oriented_cast
#print axioms PairedWords.residuePerm
#print axioms PairedWords.residue_equation
#print axioms PairedWords.PeriodicCell
#print axioms PairedWords.PeriodicCell.residue
#print axioms PairedWords.PeriodicCell.same

end PairedWords
end
