import OrbitVariation

/-! # Equality in the total variation inequality and positivity of the orbit density -/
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
open scoped ComplexOrder

theorem orbit_integrable {N : Side} {v : OrbitVector N} (h : RG.Envelope v) :
    Integrable (fun u => beamZ N (v u)) (city N) := by
  obtain ⟨C,hC⟩ := h.cost
  exact (contraction N).integrable_comp
    (Integrable.of_bound h.meas.aestronglyMeasurable C (ae_of_all _ hC))

theorem orbit_nonnegative {N : Side} {v : OrbitVector N}
    (h : RG.Envelope v) (he : orbitNorm v ≤ (orbitValue v).re) :
    ∀ᵐ u ∂city N, 0 ≤ beamZ N (v u) := by
  have hi := orbit_integrable h
  have hr : Integrable (fun u => (beamZ N (v u)).re) (city N) := hi.re
  have hh : ∫ u, ‖beamZ N (v u)‖ - (beamZ N (v u)).re ∂city N = 0 := by
    refine le_antisymm ?_ (integral_nonneg (fun u => sub_nonneg.mpr (Complex.re_le_norm _)))
    rw [integral_sub hi.norm hr,sub_nonpos]
    exact he.trans_eq (integral_re hi).symm
  have ha := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all (city N) fun u => sub_nonneg.mpr (Complex.re_le_norm _)) (hi.norm.sub hr)).mp hh
  filter_upwards [ha] with u hu
  exact Complex.re_eq_norm.mp (sub_eq_zero.mp hu).symm

theorem orbitNorm_agrees {N : Side} {v w : OrbitVector N} (h : v =ᵐ[city N] w) :
    orbitNorm v = orbitNorm w := by
  apply integral_congr_ae
  filter_upwards [h] with u hu
  rw [hu]

end
end Paper.Occupied
