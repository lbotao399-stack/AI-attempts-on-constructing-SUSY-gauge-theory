import Step08UnsignedCoisometry
namespace Paper
open Matrix Complex
open scoped BigOperators
noncomputable section
variable {Cell Site : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Site] [DecidableEq Site]

def physicalMeasuredSpinPair (X : Type*) [DecidableEq X]
    (c : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (X × Fin 4 × Fin 3) (X × Fin 4 × Fin 3) ℂ :=
  fun i j => if i.1=j.1 ∧ i.2.2=j.2.2 then c i.2.1 j.2.1 else 0

theorem actualMeasuredSpinIntertwiner (owner : Site → Cell)
    (T : Site → Matrix (Fin 3) (Fin 3) ℂ)
    (c : Matrix (Fin 4) (Fin 4) ℂ) :
    ownedUnsignedRow owner T * physicalMeasuredSpinPair Site c =
      physicalMeasuredSpinPair Cell c * ownedUnsignedRow owner T := by
  classical
  ext ⟨i,s,a⟩ ⟨x,t,b⟩
  have hl : (ownedUnsignedRow owner T * physicalMeasuredSpinPair Site c)
      (i,s,a) (x,t,b) =
      if owner x=i then (1/9:ℂ)*T x a b*c s t else 0 := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (x,s,b)]
    · by_cases hx : owner x=i <;> simp [ownedUnsignedRow,physicalMeasuredSpinPair,hx]
    · intro y _ hy
      rcases y with ⟨z,u,e⟩
      by_cases hz : z=x
      · subst z
        by_cases hu : u=s
        · subst u
          have he : e≠b := fun he=>hy (by subst e; rfl)
          simp [ownedUnsignedRow,physicalMeasuredSpinPair,he]
        · simp [ownedUnsignedRow,physicalMeasuredSpinPair,Ne.symm hu]
      · simp [ownedUnsignedRow,physicalMeasuredSpinPair,hz]
    · simp
  have hr : (physicalMeasuredSpinPair Cell c * ownedUnsignedRow owner T)
      (i,s,a) (x,t,b) =
      if owner x=i then (1/9:ℂ)*T x a b*c s t else 0 := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (i,t,a)]
    · by_cases hx : owner x=i
      · simp [ownedUnsignedRow,physicalMeasuredSpinPair,hx]
        <;> ring
      · simp [ownedUnsignedRow,physicalMeasuredSpinPair,hx]
    · intro y _ hy
      rcases y with ⟨j,u,e⟩
      by_cases hj : j=i
      · subst j
        by_cases hu : u=t
        · subst u
          have he : e≠a := fun he=>hy (by subst e; rfl)
          simp [ownedUnsignedRow,physicalMeasuredSpinPair,Ne.symm he]
        · simp [ownedUnsignedRow,physicalMeasuredSpinPair,hu]
      · simp [ownedUnsignedRow,physicalMeasuredSpinPair,Ne.symm hj]
    · simp
  exact hl.trans hr.symm

theorem actualMeasuredSpinCoisometry (owner : Site → Cell)
    (T : Site → Matrix (Fin 3) (Fin 3) ℂ)
    (c : Matrix (Fin 4) (Fin 4) ℂ)
    (hT : ∀ x, T x * (T x)ᴴ=1)
    (hreal : ∀ x a b, star (T x a b)=T x a b)
    (hcard : ∀ i : Cell, (Finset.univ.filter fun x => owner x=i).card=81) :
    ownedUnsignedRow owner T * physicalMeasuredSpinPair Site c *
      (ownedUnsignedRow owner T)ᵀ = physicalMeasuredSpinPair Cell c := by
  have he : (ownedUnsignedRow owner T)ᴴ=(ownedUnsignedRow owner T)ᵀ := by
    ext ⟨x,t,b⟩ ⟨i,s,a⟩
    by_cases hx : owner x=i ∧ s=t <;>
      simp [Matrix.conjTranspose_apply,Matrix.transpose_apply,ownedUnsignedRow,hreal,hx]
  rw [actualMeasuredSpinIntertwiner owner T c, Matrix.mul_assoc, ←he,
    unsigned_owned_coisometry owner T hT hcard, mul_one]
end
end Paper
#print axioms Paper.actualMeasuredSpinIntertwiner
#print axioms Paper.actualMeasuredSpinCoisometry
