import ReadingFit.Coordinates

/-! A flat two-slot calculation. The rows at six and eight have spin phases minus one and plus one as indicated. The spaces here are the unrestricted ordered spinor spaces. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

open LatticeCharacter (spinPhase)
open scoped Classical

def first : Multi := fun μ => if μ = 0 then 1 else 0

theorem first_mass : mass first = 1 := by
  simp [mass,first,Fin.sum_univ_succ]

def p6 : BasisAt 6 :=
  ⟨[(0,0,0),(0,1,0)],by simp [weight,degree,mass_zero]⟩

def p8 : BasisAt 8 :=
  ⟨[(first,0,0),(0,1,0)],by simp [weight,degree,first_mass,mass_zero]⟩

def q8 : BasisAt 8 :=
  ⟨[(first,0,0),(0,2,0)],by simp [weight,degree,first_mass,mass_zero]⟩

theorem different : p8 ≠ q8 := by
  intro e
  have t := congrArg Subtype.val e
  simp [p8,q8] at t

theorem sign6 : phase p6.val = -1 := by
  simp [p6,phase,spinPhase,Complex.I_mul_I]

theorem sign8 : phase p8.val = -1 := by
  simp [p8,phase,spinPhase,Complex.I_mul_I]

theorem wrong8 : phase q8.val = 1 := by
  simp [q8,phase,spinPhase,Complex.I_mul_I]

def raiseRow : DataAt 6 →ₗ[ℂ] DataAt 8 :=
  LinearMap.pi fun j => if j = q8 then LinearMap.proj p6 else 0

def lowerRow : DataAt 8 →ₗ[ℂ] DataAt 6 :=
  LinearMap.pi fun j => if j = p6 then LinearMap.proj p8 else 0

theorem upper_pair (v : DataAt 6) : raiseRow v q8 = v p6 := by simp [raiseRow]

theorem lower_pair (v : DataAt 8) : lowerRow v p6 = v p8 := by simp [lowerRow]

theorem nilpotent (v : DataAt 6) : lowerRow (raiseRow v) = 0 := by
  funext j
  simp only [lowerRow,LinearMap.pi_apply]
  split <;> simp [raiseRow,different]

theorem down_spin (v : DataAt 8) : lowerRow (spinFlat 8 v) = spinFlat 6 (lowerRow v) := by
  funext j
  by_cases h : j = p6
  · rw [h,lower_pair]
    change phase p8.val * v p8 = phase p6.val * lowerRow v p6
    rw [lower_pair,sign6,sign8]
  · simp [spinFlat,lowerRow,h]

end VisibleFlow

#print axioms VisibleFlow.first_mass
#print axioms VisibleFlow.different
#print axioms VisibleFlow.sign6
#print axioms VisibleFlow.sign8
#print axioms VisibleFlow.wrong8
#print axioms VisibleFlow.upper_pair
#print axioms VisibleFlow.lower_pair
#print axioms VisibleFlow.nilpotent
#print axioms VisibleFlow.down_spin
