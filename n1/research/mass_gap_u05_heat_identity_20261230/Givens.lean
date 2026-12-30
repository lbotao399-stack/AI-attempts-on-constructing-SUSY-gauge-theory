import ThermalWords.UnitaryControl

/-! A two-column complex rotation. All untouched rows and columns remain those of the identity. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {N k : ℕ} {M D T X : Kernel N} {w : Fin k → Fin N}
variable {i j b : Fin N} {a z : ℂ}

def rotatePair (i j : Fin N) (a z : ℂ) : Kernel N :=
  fun r c => if c=i then (if r=i then star a else 0) + (if r=j then star z else 0)
    else if c=j then (if r=i then -z else 0) + (if r=j then a else 0)
    else if r=c then 1 else 0

theorem turned (X : Kernel N) (i j : Fin N) (a z : ℂ) (r c : Fin N) :
    (X * rotatePair i j a z) r c =
      if c=i then X r i * star a + X r j * star z
      else if c=j then X r i * (-z) + X r j * a
      else X r c := by
  rw [Matrix.mul_apply]
  by_cases h : c=i
  · simp [rotatePair,h,mul_add,mul_ite,Finset.sum_add_distrib]
  by_cases e : c=j
  · simp only [rotatePair,if_neg h,if_pos e,mul_add,Finset.sum_add_distrib]
    simp [mul_ite]
  · simp [rotatePair,h,e,mul_ite]

theorem untouched (i j : Fin N) (a z : ℂ) {r : Fin N} (h : r ≠ i) (g : r ≠ j) :
    ∀ c, rotatePair i j a z r c = basisRow r c := by
  intro c
  by_cases p : c=i
  · simp [rotatePair,basisRow,p,h,g]
  by_cases q : c=j
  · rw [q]
    simp [rotatePair,basisRow,h,g]
  · simp [rotatePair,basisRow,p,q]

theorem turned_unitary (ij : i ≠ j) (e : a * star a + z * star z = 1) :
    star (rotatePair i j a z) * rotatePair i j a z = 1 := by
  change a * conj a + z * conj z = 1 at e
  ext r c
  rw [turned]
  simp only [Matrix.star_apply,Matrix.one_apply]
  by_cases p : c = i
  · subst c
    by_cases q : r = i
    · subst r
      simp [rotatePair,ij,ij.symm,e]
    by_cases q' : r = j
    · subst r
      simp [rotatePair,ij,ij.symm]
      ring
    · simp [rotatePair,ij,ij.symm,q,q',Ne.symm q,Ne.symm q']
  by_cases s : c = j
  · subst c
    by_cases q : r = i
    · subst r
      simp [rotatePair,ij,ij.symm]
      ring
    by_cases q' : r = j
    · subst r
      simp [rotatePair,ij,ij.symm]
      linear_combination e
    · simp [rotatePair,ij,ij.symm,q,q',Ne.symm q,Ne.symm q']
  · rw [if_neg p,if_neg s,untouched _ _ _ _ p s]
    simp [basisRow,eq_comm]

#print axioms ThermalWords.rotatePair
#print axioms ThermalWords.turned
#print axioms ThermalWords.untouched
#print axioms ThermalWords.turned_unitary

end ThermalWords
end
