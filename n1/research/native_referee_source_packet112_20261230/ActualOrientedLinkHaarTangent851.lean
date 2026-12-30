import Paper.Variation
import Paper.Identities

noncomputable section
namespace Paper.ActualFirstLinkPush851
variable {N : ℕ+}

theorem first_ne_of_coarse_ne {x y:Lattice N} {i j:Fin 4}
    (h:(y,j)≠(x,i)) : ((fineSite y,j):Lattice (N*2)×Fin 4)≠(fineSite x,i) := by
  intro e
  apply h
  exact Prod.ext (site_injective (congrArg Prod.fst e)) (congrArg (fun z:Lattice (N*2)×Fin 4=>z.2) e)

theorem second_ne_first (x y:Lattice N) (i j:Fin 4) :
    ((fineSite y+unitStep j,j):Lattice (N*2)×Fin 4)≠(fineSite x,i) :=
  fun e=>site_odd x y j (congrArg Prod.fst e)

theorem fermionLinks_turn_first (x:Lattice N) (i:Fin 4) (a:Fin 3) (t:ℝ)
    (U:GaugeField (N*2)) :
    fermionLinks (turnLink (fineSite x,i) a t U)=turnLink (x,i) a t (fermionLinks U) := by
  funext e
  rcases e with ⟨y,j⟩
  by_cases h:(y,j)=(x,i)
  · have hy:y=x:=congrArg Prod.fst h
    have hj:j=i:=congrArg Prod.snd h
    subst y
    subst j
    unfold fermionLinks turnLink
    rw [Function.update_self,Function.update_of_ne (second_ne_first x x i i),Function.update_self,mul_assoc]
  · unfold fermionLinks turnLink
    rw [Function.update_of_ne (first_ne_of_coarse_ne h),
      Function.update_of_ne (second_ne_first x y i j),Function.update_of_ne h]

def turnRight {K:ℕ+} (e:Lattice K×Fin 4) (a:Fin 3) (t:ℝ) (U:GaugeField K):GaugeField K :=
  Function.update U e (U e * arc a t)

theorem first_ne_second (x y:Lattice N) (i j:Fin 4) :
    ((fineSite y,j):Lattice (N*2)×Fin 4)≠(fineSite x+unitStep i,i) :=
  fun e=>site_odd y x i (congrArg Prod.fst e).symm

theorem second_ne_of_coarse_ne {x y:Lattice N} {i j:Fin 4}
    (h:(y,j)≠(x,i)) :
    ((fineSite y+unitStep j,j):Lattice (N*2)×Fin 4)≠(fineSite x+unitStep i,i) := by
  intro e
  have hj:j=i := congrArg (fun z:Lattice (N*2)×Fin 4=>z.2) e
  subst j
  have he:fineSite y+unitStep i=fineSite x+unitStep i:=congrArg Prod.fst e
  exact h (Prod.ext (site_injective (add_right_cancel he)) rfl)

theorem fermionLinks_turn_second_right (x:Lattice N) (i:Fin 4) (a:Fin 3) (t:ℝ)
    (U:GaugeField (N*2)) :
    fermionLinks (turnRight (fineSite x+unitStep i,i) a t U)=turnRight (x,i) a t (fermionLinks U) := by
  funext e
  rcases e with ⟨y,j⟩
  by_cases h:(y,j)=(x,i)
  · have hy:y=x:=congrArg Prod.fst h
    have hj:j=i:=congrArg Prod.snd h
    subst y
    subst j
    unfold fermionLinks turnRight
    rw [Function.update_of_ne (first_ne_second x x i i),Function.update_self,Function.update_self,mul_assoc]
  · unfold fermionLinks turnRight
    rw [Function.update_of_ne (first_ne_second x y i j),
      Function.update_of_ne (second_ne_of_coarse_ne h),Function.update_of_ne h]

open MeasureTheory

theorem turnRight_preserves {K:ℕ+} (e:Lattice K×Fin 4) (a:Fin 3) (t:ℝ) :
    MeasurePreserving (turnRight e a t) (gaugeMeasure K) (gaugeMeasure K) := by
  have k:turnRight e a t=fun U i=>U i*(if i=e then arc a t else 1):=by
    funext U i
    unfold turnRight
    by_cases h:i=e
    · subst i; simp
    · simp [h]
  rw [k]
  unfold gaugeMeasure
  exact measurePreserving_pi (fun _ : Lattice K×Fin 4=>haar) (fun _=>haar)
    fun i=>haar_right _

theorem orientedReverse (u:SU2)(a:Fin 3)(t:ℝ):
    (u*arc a (-t))⁻¹=arc a t*u⁻¹ := by
  have h : arc a (-t)= (arc a t)⁻¹ :=by
    apply eq_inv_of_mul_eq_one_left
    rw [←arc_add,neg_add_cancel,arc_zero]
  rw [h,mul_inv_rev,inv_inv]

open scoped Matrix
open Matrix Complex

theorem actualRightTangent (u:SU2) (a:Fin 3) :
    (∑ c:Fin 3, Paper.adjoint u c a • ((I • Paper.pauli c) * u.val)) =
       u.val * (I • Paper.pauli a) := by
  simp only [smul_comm (Paper.adjoint u _ _) I,←Matrix.smul_mul,
    ←Matrix.sum_mul,←Finset.smul_sum]
  rw [Paper.adjoint_spec,Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  have hu := (Matrix.mem_specialUnitaryGroup_iff.mp u.property).1
  rw [Matrix.mem_unitaryGroup_iff'] at hu
  rw [Matrix.mul_assoc (u.val*Paper.pauli a),hu,mul_one]

#print axioms first_ne_of_coarse_ne
#print axioms second_ne_first
#print axioms fermionLinks_turn_first

#print axioms first_ne_second
#print axioms second_ne_of_coarse_ne
#print axioms fermionLinks_turn_second_right
#print axioms turnRight_preserves
#print axioms orientedReverse
#print axioms actualRightTangent
end Paper.ActualFirstLinkPush851
