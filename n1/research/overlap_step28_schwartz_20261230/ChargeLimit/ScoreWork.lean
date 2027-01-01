import ChargeLimit.ScoreWard

/-! Pair the averaged force against a transversely varying potential. A nonflat transverse field cannot have zero symmetric force. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

open Equation (Edge spot)
variable {p : Force.Face N} {e : Edge N} {r : Bool}

open Whitney (induced pairFaces minimizing schur)

def work (A : Edges N) : Module.Dual ℝ (Edges N) where
  toFun := induced A
  map_add' := by
    intro B C
    rw [induced,map_add,Whitney.add_right]; rfl
  map_smul' := by
    intro c B
    rw [induced,map_smul,Whitney.scale_right]; rfl

lemma work_eq (A : Edges N) :
    ∑ i, ∑ x, A i x * inducedForce A (x,i) = -schur A / 2 := by
  have he := congrArg (work A) (basis A)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  change ∑ i, ∑ x, A i x * induced A (needle (x,i)) =
    pairFaces (minimizing N A) (minimizing N A) at he
  rw [Whitney.self] at he
  rw [schur,← he]
  simp only [inducedForce,← mul_div_assoc,mul_neg,← Finset.sum_div,Finset.sum_neg_distrib]

def Transverse (A : Edges N) := ∀ i x, A i (x+unitStep i) = A i x

lemma transverse_work {A : Edges N} (h : Transverse A) :
    ∑ i, ∑ x, A i x * symmetricForce A i x = -schur A / 2 := by
  rw [← work_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ∑ x, A i x * inducedForce A (x-unitStep i,i) =
      ∑ x, A i x * inducedForce A (x,i) := by
    rw [← Whitney.shift (fun x => A i x * inducedForce A (x-unitStep i,i)) (unitStep i)]
    simp only [h i,add_sub_cancel_right]
  simp only [symmetricForce,average,← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib]
  rw [he,add_self_div_two]

theorem work_ne {A : Edges N} (h : Transverse A) (hn : curl A ≠ 0) :
    ∃ i x, symmetricForce A i x ≠ 0 := by
  by_contra! hz
  have he := transverse_work h
  simp [hz] at he
  exact hn ((Whitney.flat A).mp (by linarith))

end ChargeLimit.Tree
