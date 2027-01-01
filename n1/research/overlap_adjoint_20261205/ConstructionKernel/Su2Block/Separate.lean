import Su2Block.Free

/-! Reordering the original product of normalized SU(2) Haar measures separates out the last link on each straight three-link path. -/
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

def separate (n : ℕ) : Config (n*3) ≃ᵐ Fiber n × Config n :=
  (MeasurableEquiv.piCongrLeft (fun _ : Link (n*3) => SU2) (linkOrder n)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => SU2))

theorem separate_free (U : Config (n*3)) (i : Free n) : (separate n U).1 i = U i.val := rfl

theorem separate_last (U : Config (n*3)) (e : Link n) : (separate n U).2 e = U (piece e 2) := rfl

theorem separate_haar (n : ℕ) :
    MeasurePreserving (separate n) (linkMeasure (n*3)) ((fiberHaar n).prod (linkMeasure n)) := by
  have h := measurePreserving_piCongrLeft (fun _ : Link (n*3) => gaugeHaar) (linkOrder n)
  exact (measurePreserving_sumPiEquivProdPi (fun _ => gaugeHaar)).comp
    (MeasurePreserving.symm _ h)

def path (U : Config (n*3)) : Config n := fun e => U (piece e 0) * U (piece e 1) * U (piece e 2)

def leading (w : Fiber n) : Config n := fun e => w (first e) * w (second e)

theorem leading_continuous (n : ℕ) : Continuous (leading (n:=n)) :=
  continuous_pi fun e => (continuous_apply (first e)).mul (continuous_apply (second e))

theorem path_continuous (n : ℕ) : Continuous (path (n:=n)) :=
  continuous_pi fun e => ((continuous_apply (piece e 0)).mul
    (continuous_apply (piece e 1))).mul (continuous_apply (piece e 2))

end XuGap.Su2Construction.Block
end
