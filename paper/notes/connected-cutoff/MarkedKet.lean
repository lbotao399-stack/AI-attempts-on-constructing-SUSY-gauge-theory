import NativeDensity

/-! # Bare marks as vectors in the native flow

Insert the source between the coordinate map and its adjoint. The
vacuum contraction is then available directly to the vector block map. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant ConnectedCutoff
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
variable {N a B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ t : ℝ}

def coordinatesL (c d : Site N) : Wave (Single N) →L[ℂ] Wave (Component N) :=
  LinearMap.toContinuousLinearMap
    { toFun := coordinates c d
      map_add' := by
        intro x y
        simp only [coordinates,returnWave,unseam,map_add]
      map_smul' := coordinates_smul c d }

def mark (c d : Site N) (x : Grassmann N) (v : Wave (Single N)) : Wave (Single N) :=
  (coordinatesL c d).adjoint
    (acts (rawSource (physicalJ N) (physicalJ_skew N) x) (coordinatesL c d v))

theorem mark_inner (c d : Site N) (x : Grassmann N) (u v : Wave (Single N)) :
    inner ℂ u (mark c d x v) = inner ℂ (coordinates c d u)
      (acts (rawSource (physicalJ N) (physicalJ_skew N) x) (coordinates c d v)) := by
  rw [mark,ContinuousLinearMap.adjoint_inner_right]
  rfl

def initialMark (P : Grasp Y B δ) (clip : RG.Clip) (b t : ℝ)
    (O : GaugeField (Domain a B) → Grassmann (CSide a B))
    (U : GaugeField (Domain a B)) : Wave (Single (CSide a B)) :=
  mark (northZ a B) (opposite _) (O U) (bareVector P clip b t (portLinks U))

theorem initial_mark_inner (P : Grasp Y B δ) (clip : RG.Clip) (b t : ℝ)
    (O : GaugeField (Domain a B) → Grassmann (CSide a B)) (U : GaugeField (Domain a B)) :
    inner ℂ (mateK (CSide a B)) (initialMark P clip b t O U) = bareReading P clip b t O U :=
  mark_inner _ _ _ _ _

theorem initial_mark_integral (P : Grasp Y B δ) (clip : RG.Clip) (b : ℝ)
    (k : P.roundZ ≤ (CSide a B).val) (ht : 0 < t) (hd : 2*t ≤ δ)
    (O : GaugeField (Domain a B) → Grassmann (CSide a B)) :
    (∫ U, inner ℂ (mateK (CSide a B)) (initialMark P clip b t O U) ∂gaugeMeasure (Domain a B)) =
      latticeIntegral 0 (actionCutoff t b (flowAction clip)) O / massIntegral (CSide a B) := by
  simp_rw [initial_mark_inner]
  exact bare_integral P clip b k ht hd O

end
end Paper.Occupied
