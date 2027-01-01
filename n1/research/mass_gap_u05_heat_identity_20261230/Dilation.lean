import ThermalWords.AllRanks

/-! Reciprocal rescaling of the two halves of a filled CAR system, with no change of bra. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
variable {r : ℂ}

def weight (r : ℂ) (q : Letter (Slot n)) : ℂ :=
  if q.1 = occupation q.2 then r else r⁻¹

def dilate (r : ℂ) : Fermions (Slot n) A where
  creation j := weight r (true,j) • F.creation j
  removal j := weight r (false,j) • F.removal j
  vacuum := F.vacuum

theorem dilated (r : ℂ) (i : Letter (Slot n)) :
    letter (dilate F r) i = weight r i • letter F i := by
  rcases i with ⟨_|_,j⟩ <;> rfl

theorem weight_cancel (hr : r ≠ 0) (u v : Letter (Slot n)) :
    weight r u * weight r v * contraction u v = contraction u v := by
  rcases u with ⟨b,i⟩
  rcases v with ⟨d,j⟩
  by_cases t : i = j
  · subst j
    cases b <;> cases d <;> cases e : occupation i <;> simp [weight,e,contraction,hr]
  · simp [contraction,t]

theorem dilate_filled (h : Filled F occupation) (hr : r ≠ 0) :
    Filled (dilate F r) occupation := by
  refine ⟨h.normalized,?_,?_,?_⟩
  · intro u v
    change ac _ _ = _
    rw [dilated,dilated,ac_scale,scale_ac,ac_letter h,← mul_smul,← mul_smul,
      weight_cancel hr]
  · intro u hu T
    rw [dilated,smul_mul_assoc]
    simp [dilate,h.left u hu T]
  · intro u hu T
    rw [dilated,mul_smul_comm]
    simp [dilate,h.right u hu T]

#print axioms ThermalWords.weight
#print axioms ThermalWords.dilate
#print axioms ThermalWords.dilated
#print axioms ThermalWords.weight_cancel
#print axioms ThermalWords.dilate_filled

end ThermalWords
end
