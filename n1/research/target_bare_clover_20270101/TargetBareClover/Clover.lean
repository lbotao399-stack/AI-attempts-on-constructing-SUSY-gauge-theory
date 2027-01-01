import TargetBareClover.Observable

/-! Four distinct rooted readings. A negative step changes the orientation, hence its coefficient. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open scoped ComplexConjugate

def clover (U : Links) (i j : Fin 4) (a : Fin 3) : ℂ :=
  (signal a (face U i j true true) - signal a (face U i j true false)
  - signal a (face U i j false true) + signal a (face U i j false false)) / 4

def sign (s : Bool) : ℂ := if s then 1 else -1

theorem average (U : Links) (i j : Fin 4) (a : Fin 3) :
    clover U i j a =
      (∑ s, ∑ t, sign s * sign t * signal a (face U i j s t)) / 4 := by
  simp only [Fintype.sum_bool,sign,↓reduceIte,Bool.false_eq_true,clover]
  ring

theorem clover_real (U : Links) (i j : Fin 4) (a : Fin 3) :
    conj (clover U i j a) = clover U i j a := by
  simp only [clover,map_div₀,map_add,map_sub,map_ofNat,signal_real]

theorem clover_swap (U : Links) (i j : Fin 4) (a : Fin 3) :
    clover U j i a = -clover U i j a := by
  simp only [clover,face_swap U i j,signal_inv]
  ring

theorem clover_poly (i j : Fin 4) (a : Fin 3) :
    polynomial (fun U => clover U i j a) := by
  simp only [average,div_eq_mul_inv]
  exact times (total fun s => total fun t =>
    times (constant _) (observes (coordinates_face i j s t) a)) (constant _)

theorem col_head {M : Mat} {i k : Fin 4} {p : Bool} (h : column M i k p) :
    (M k i : ℂ) = sign p := by
  unfold column at h
  have hk := congrFun h k
  cases p <;> simp [Matrix.col,displacement] at hk <;> simp [hk,sign]

theorem col_tail {M : Mat} {i k : Fin 4} {p : Bool} (h : column M i k p)
    (r : Fin 4) (e : r ≠ k) : M r i = 0 := by
  unfold column at h
  have hr := congrFun h r
  cases p <;> simpa [Matrix.col,displacement,Pi.single_eq_of_ne e] using hr

theorem clover_pull {M : Mat} {U V : Links} (g : PulledBack M U V)
    {i j k l : Fin 4} {p q : Bool} (h : column M i k p) (r : column M j l q)
    (a : Fin 3) :
    clover V i j a = ((M k i * M l j : ℤ) : ℂ) * clover U k l a := by
  simp only [clover,face_pull g h r,Int.cast_mul,col_head h,col_head r]
  cases p <;> cases q <;> simp [sign,carry] <;> ring

end
end TargetBareClover

#print axioms TargetBareClover.clover
#print axioms TargetBareClover.sign
#print axioms TargetBareClover.average
#print axioms TargetBareClover.clover_real
#print axioms TargetBareClover.clover_swap
#print axioms TargetBareClover.clover_poly
#print axioms TargetBareClover.col_head
#print axioms TargetBareClover.col_tail
#print axioms TargetBareClover.clover_pull
