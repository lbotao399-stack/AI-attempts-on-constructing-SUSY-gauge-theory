import Su2Block.Density

/-! Exact disintegration on the whole image. A general linear functional of all exterior coefficients is accepted as input to the next step. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable (D : Density (n*3))

def pushWeight (p : Bra (Slot n)) (U : Config (n*3)) : ℂ :=
  D.read U (pull (mean U) (1/3) p)

theorem push_bounded (p : Bra (Slot n)) : Bounded (n*3) (pushWeight D p) :=
  (observable_pull mean (mean_continuous n) (1/3) (.const p)).read D.read D.bounded

def block : Density n where
  read V := {
    toFun := fun p => integrateFiber (pushWeight D p) V
    map_add' := by
      intro p q
      have he : pushWeight D (p+q) = fun U => pushWeight D p U + pushWeight D q U := by
        funext U
        rw [pushWeight,map_add,map_add,pushWeight,pushWeight]
      rw [he,integrateFiber,integrateFiber,integrateFiber]
      exact integral_add ((push_bounded D p).slice V) ((push_bounded D q).slice V)
    map_smul' := by
      intro z p
      have he : pushWeight D (z • p) = fun U => z * pushWeight D p U := by
        funext U
        rw [pushWeight,map_smul,map_smul,smul_eq_mul,pushWeight]
      rw [he,integrateFiber,integrateFiber,integral_const_mul]
      rfl }
  bounded p := (push_bounded D p).fiber

theorem block_density (V : Config n) (p : Bra (Slot n)) :
    (block D).read V p = ∫ w, D.read (rebuild V w) (pull (mean (rebuild V w)) (1/3) p)
      ∂fiberHaar n := rfl

theorem block_zero (V : Config n) :
    (block D).read V 1 = integrateFiber (fun U => D.read U 1) V := by
  rw [block_density]
  simp only [pull_unit,integrateFiber]

theorem block_total : total (block D) = total D := by
  simp only [total,block_zero]
  exact (haar_formula (D.bounded 1).integrable).2

theorem retained {P : Config n → Bra (Slot n)} (h : Observable n (Slot n) P) :
    (∫ V, (block D).read V (P V) ∂linkMeasure n) =
      ∫ U, D.read U (pull (mean U) (1/3) (P (path U))) ∂linkMeasure (n*3) := by
  have hq := observable_pull mean (mean_continuous n) (1/3) (h.precomp (path_continuous n).measurable)
  have he := (haar_formula (hq.read D.read D.bounded).integrable).2
  simp only [integrateFiber,rebuild_path] at he
  exact he

theorem block_mark {P : Config n → Bra (Slot n)} (h : Observable n (Slot n) P) :
    total (mark (block D) h) = total (mark D
      (observable_pull mean (mean_continuous n) (1/3) (h.precomp (path_continuous n).measurable))) := by
  simp only [total,mark,LinearMap.comp_apply,LinearMap.mulRight_apply,one_mul]
  exact retained D h

end XuGap.Su2Construction.Block
end
