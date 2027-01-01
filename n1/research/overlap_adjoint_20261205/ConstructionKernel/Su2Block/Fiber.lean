import Su2Block.Separate

/-! A continuous bijection on the entire gauge space with one ordered-product variable per coarse edge. No coarse admissibility test enters the substitution. -/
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

def shear (n : ℕ) : Fiber n × Config n ≃ᵐ Fiber n × Config n where
  toFun z := (z.1,leading z.1 * z.2)
  invFun z := (z.1,(leading z.1)⁻¹ * z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := (continuous_fst.prodMk
    (((leading_continuous n).comp continuous_fst).mul continuous_snd)).measurable
  measurable_invFun := (continuous_fst.prodMk
    (((leading_continuous n).comp continuous_fst).inv.mul continuous_snd)).measurable

theorem translate_links (V : Config n) :
    MeasurePreserving (fun U : Config n => V * U) (linkMeasure n) (linkMeasure n) := by
  exact measurePreserving_pi (fun _ => gaugeHaar) (fun _ => gaugeHaar)
    (fun i => measurePreserving_mul_left gaugeHaar (V i))

theorem shear_haar (n : ℕ) : MeasurePreserving (shear n)
    ((fiberHaar n).prod (linkMeasure n)) ((fiberHaar n).prod (linkMeasure n)) := by
  letI := links_probability n
  exact (MeasurePreserving.id _).skew_product
    (g:=fun w U => leading w * U)
    (((leading_continuous n).comp continuous_fst).mul continuous_snd).measurable
    (.of_forall fun w => (translate_links (leading w)).map_eq)

def coordinates (n : ℕ) : Config (n*3) ≃ᵐ Fiber n × Config n :=
  (separate n).trans (shear n)

def rebuild (V : Config n) (w : Fiber n) : Config (n*3) := (coordinates n).symm (w,V)

theorem coordinate_path (U : Config (n*3)) : (coordinates n U).2 = path U := rfl

theorem rebuild_path (V : Config n) (w : Fiber n) : path (rebuild V w) = V :=
  by rw [← coordinate_path,rebuild,MeasurableEquiv.apply_symm_apply]

theorem all_fibers (n : ℕ) : Function.Surjective (path (n:=n)) :=
  fun V => ⟨rebuild V 1,rebuild_path V 1⟩

theorem rebuild_free (V : Config n) (w : Fiber n) (i : Free n) : rebuild V w i.val = w i :=
  congrArg (fun z => z.1 i) ((coordinates n).apply_symm_apply (w,V))

theorem rebuild_solved (V : Config n) (w : Fiber n) (e : Link n) :
    rebuild V w (piece e 2) = (w (first e) * w (second e))⁻¹ * V e := by
  have h := congrFun (rebuild_path V w) e
  change rebuild V w (first e).val * rebuild V w (second e).val * rebuild V w (piece e 2) = V e at h
  rw [rebuild_free,rebuild_free] at h
  rw [← h,inv_mul_cancel_left]

end XuGap.Su2Construction.Block
end
