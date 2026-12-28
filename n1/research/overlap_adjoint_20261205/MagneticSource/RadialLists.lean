import ModePoint
import NativeAverage

/-!
# One signed step changes a shortest ordered path by exactly one insertion or cancellation
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite stepVector_opposite opposite_opposite axisBlocks)
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add torusShift_zero)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualMagneticPathTransport
open XuGap.ActualNativeFinitePath
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeInverseSum (liftFreq radius)
open XuGap.MagneticSpin947 (Spin)
variable {n : ℕ} [NeZero n] {A : Config n} {δ D : ℝ}

def axisPiece (z : Index) (i : Fin 4) : List Step :=
  List.replicate (z i).toNat (i,true) ++ List.replicate (-z i).toNat (i,false)

theorem axis_edit (z : Index) (s : Step) :
    axisPiece (z+stepVector s) s.1 = s :: axisPiece z s.1 ∨
      axisPiece z s.1 = opposite s :: axisPiece (z+stepVector s) s.1 := by
  rcases s with ⟨i,_|_⟩
  · by_cases h : z i ≤ 0
    · left
      simp only [axisPiece,Pi.add_apply,stepVector,↓reduceIte,Bool.false_eq_true]
      rw [show (z i + -1).toNat = 0 by omega,show (z i).toNat=0 by omega,
        show (-(z i + -1)).toNat = (-z i).toNat+1 by omega]
      simp [List.replicate_succ]
    · right
      simp only [axisPiece,Pi.add_apply,stepVector,opposite,↓reduceIte,Bool.false_eq_true,Bool.not_false]
      rw [show (-(z i + -1)).toNat=0 by omega,show (-z i).toNat=0 by omega,
        show (z i).toNat = (z i + -1).toNat+1 by omega]
      simp [List.replicate_succ]
  · by_cases h : 0 ≤ z i
    · left
      simp only [axisPiece,Pi.add_apply,stepVector,↓reduceIte]
      rw [show (-(z i+1)).toNat=0 by omega,show (-z i).toNat=0 by omega,
        show (z i + 1).toNat = (z i).toNat+1 by omega]
      simp [List.replicate_succ]
    · right
      simp only [axisPiece,Pi.add_apply,stepVector,opposite,↓reduceIte,Bool.not_true]
      rw [show (z i + 1).toNat = 0 by omega,show (z i).toNat=0 by omega,
        show (-z i).toNat = (-(z i+1)).toNat+1 by omega]
      simp [List.replicate_succ]

theorem edit_shortest (z : Index) (s : Step) :
    ∃ l r : List Step, (shortest z = l++r ∧ shortest (z+stepVector s) = l++s::r) ∨
      (shortest z = l++opposite s::r ∧ shortest (z+stepVector s) = l++r) := by
  have h : s.1 ∈ List.finRange 4 := List.mem_finRange _
  obtain ⟨l,r,e⟩ := List.append_of_mem h
  have d := List.nodup_finRange 4
  rw [e,List.nodup_append] at d
  have p : s.1 ∉ l := fun h => d.2.2 h List.mem_cons_self
  have q := (List.nodup_cons.mp d.2.1).1
  have outside (t : List (Fin 4)) (ne : s.1 ∉ t) :
      t.flatMap (axisPiece (z+stepVector s)) = t.flatMap (axisPiece z) := by
    induction t with
    | nil => rfl
    | cons j t ih =>
      have u : j ≠ s.1 := fun r => ne (by simp [r])
      have eq : axisPiece (z+stepVector s) j = axisPiece z j := by simp [axisPiece,stepVector,u]
      rw [List.flatMap_cons,List.flatMap_cons,eq,ih (fun h => ne (List.mem_cons_of_mem _ h))]
  have b (w : Index) : shortest w = (List.finRange 4).flatMap (axisPiece w) := rfl
  rw [b,b,e]
  simp only [List.flatMap_append,List.flatMap_cons,outside l p,outside r q]
  rcases axis_edit z s with a|a
  · exact ⟨l.flatMap (axisPiece z),axisPiece z s.1 ++ r.flatMap (axisPiece z),
      Or.inl ⟨rfl,by rw [a,List.cons_append]⟩⟩
  · exact ⟨l.flatMap (axisPiece z),axisPiece (z+stepVector s) s.1 ++ r.flatMap (axisPiece z),
      Or.inr ⟨by rw [a,List.cons_append],rfl⟩⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.axis_edit
#print axioms XuGap.MagneticGrid.edit_shortest
