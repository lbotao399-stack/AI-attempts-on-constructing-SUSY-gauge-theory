import OrbitScalar
import OrbitIdentify
/-! # Scalar insertions at the bare level and readings on the doubled gauge field -/
/-! # Normalization by the partition function of an a.e. orbit trajectory -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson MeasureTheory Filter
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open ConnectedCutoff
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
variable {B L : Side} {j r : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ d e : ℝ}
variable (P : Grasp Y B δ) (n : Side)
variable (clip : RG.Clip) (β t : ℝ)
    (f : GaugeField (Domain n B) → ℂ)

theorem orbitMark_scalar (u : Orbit (mid n B)) :
    orbitMark P clip β (fun U => f U • (1 : Grassmann (mid n B))) t u =
      f (readLinks u) • orbitMark P clip β (fun _ => 1) t u := by
  simp only [orbitMark,initialMark,mark,map_smul,smul_apply]

theorem initial_scalar_read (q : RG.BudgetPoint)
    {A : Orbit (mid n B) → Pane (mid n B)}
    (hr : Roof (mid n B) d e r A) (ht : q.threshold ≤ d) (hu : d ≤ e) (he : e ≤ δ)
    (hs : P.roundZ ≤ (mid n B).val)
    (hf : Measurable f) (hb : ∃ C, ∀ U, ‖f U‖ ≤ C) :
    retainedRatio (orbitMark P clip β (fun _ => 1) q.threshold)
      (fun u : Orbit (mid n B) => f (readLinks u) • (1 : FC (Single (mid n B)))) =
      expectation 0 (actionCutoff q.threshold β (flowAction clip))
        (fun U => f U • (1 : Grassmann (mid n B))) := by
  rw [← orbit_scalar_eq_retained]
  have h := (roof_integral P clip β hr ht hu he hs
    (Tame.smul hf hb (tame_const 1))).2
  have h0 := (roof_integral P clip β hr ht hu he hs (tame_const 1)).2
  have ez : (∫ u, f (readLinks u) * beamZ _ (orbitMark P clip β (fun _ => 1)
      q.threshold u) ∂city (mid n B)) =
        latticeIntegral 0 (actionCutoff q.threshold β (flowAction clip))
          (fun U => f U • (1 : Grassmann (mid n B))) / massIntegral (mid n B) := by
    refine Eq.trans ?_ h
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    dsimp only
    rw [orbitMark_scalar P n clip β q.threshold f u]
    exact (inner_smul_right _ _ _).symm
  change orbitValue (orbitMark P clip β (fun _ => (1 : Grassmann (mid n B))) q.threshold) = _ at h0
  rw [ez,h0,div_div_div_cancel_right₀ mass_ne]
  rfl

end
end Paper.Occupied
