import TwistedVacuum.Ket

/-! Reindexing a filled fermion basis with a unit complex phase per mode. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {P : Type} (F : Fermions P A) (e : P ≃ Q) (w : P → ℂ)

def inFrame : Fermions Q A where
  creation j := conj (w (e.symm j)) • F.creation (e.symm j)
  removal j := w (e.symm j) • F.removal (e.symm j)
  vacuum := F.vacuum

def phaseBy (b : Bool) (z : ℂ) := if b then conj z else z

theorem frame_letter (p : Bool) (i : P) :
    letter (inFrame F e w) (p,e i) = phaseBy p (w i) • letter F (p,i) := by
  cases p <;> simp [letter,inFrame,phaseBy]

theorem frame_create (i : P) :
    (inFrame F e w).creation (e i) = conj (w i) • F.creation i := by simp [inFrame]

theorem frame_remove (i : P) :
    (inFrame F e w).removal (e i) = w i • F.removal i := by simp [inFrame]

theorem phase_contact [DecidableEq P] [DecidableEq Q] (hw : ∀ i, w i * conj (w i) = 1)
    (p q : Bool) (i j : P) :
    phaseBy p (w i) * phaseBy q (w j) * contraction (p,i) (q,j) =
      contraction (p,e i) (q,e j) := by
  by_cases h : i = j
  · subst j
    cases p <;> cases q <;> simp [phaseBy,contraction,hw,mul_comm (conj (w i))]
  · simp [contraction,h]

theorem frame_filled [DecidableEq P] [DecidableEq Q] {r : P → Bool} {s : Q → Bool}
    (hf : Filled F r) (hw : ∀ i, w i * conj (w i) = 1) (ho : ∀ i, s (e i) = r i) :
    Filled (inFrame F e w) s := by
  constructor
  · exact hf.normalized
  · rintro ⟨p,x⟩ ⟨q,y⟩
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    simp only [frame_letter,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm (phaseBy q _),← smul_add,hf.car,smul_smul,phase_contact e w hw]
  · rintro ⟨p,x⟩ h U
    obtain ⟨i,rfl⟩ := e.surjective x
    change p ≠ s (e i) at h
    rw [ho] at h
    rw [frame_letter,smul_mul_assoc]
    change F.vacuum _ = _
    rw [map_smul,hf.left (p,i) h,smul_zero]
  · rintro ⟨p,x⟩ h U
    obtain ⟨i,rfl⟩ := e.surjective x
    change p = s (e i) at h
    rw [ho] at h
    rw [frame_letter,mul_smul_comm]
    change F.vacuum _ = _
    rw [map_smul,hf.right (p,i) h,smul_zero]

#print axioms TwistedVacuum.inFrame
#print axioms TwistedVacuum.phaseBy
#print axioms TwistedVacuum.frame_letter
#print axioms TwistedVacuum.frame_create
#print axioms TwistedVacuum.frame_remove
#print axioms TwistedVacuum.phase_contact
#print axioms TwistedVacuum.frame_filled

end TwistedVacuum
end
