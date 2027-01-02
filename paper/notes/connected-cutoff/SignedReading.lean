import SignedSmooth
import OrbitMass
import ThermalReading

/-! # The separated signed pairs in the expectation of the original theory -/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff
noncomputable section
variable {N : ℕ+}

theorem sharpLaw_expectation (clip : YM.RG.Clip) (b t : ℝ) (ht : t ≤ 1/2000)
    (O : GaugeField (N*2) → Grassmann N) :
    expectation 0 (actionCutoff t b (flowAction clip)) O =
      baseMoment (opposite N) (sharpLaw N clip b t) O /
        (massPartition (opposite N) (sharpLaw N clip b t) 0 : ℂ) := by
  rw [baseMoment,sharpLaw_integral,sharpLaw_vacuum_eq _ clip b t ht]
  symm
  apply sea_expectation
  intro U hU
  apply collar_regular ht
  apply (faceMask_iff U t).mp
  by_contra hn
  exact hU (by rw [bare_weight,if_neg hn])

end
end Paper.Occupied
