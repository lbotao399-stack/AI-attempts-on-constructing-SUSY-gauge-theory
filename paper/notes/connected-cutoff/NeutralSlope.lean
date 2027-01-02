import NeutralPower
import MassSlope

/-! # The neutral low-count event implies the mass derivative bound -/
namespace Paper.Reflection
open Occupied MeasureTheory
noncomputable section
variable {N : ℕ+}

theorem strip_neutral_slope (hN : Even N.val) (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (hn : 393372 ≤ N.val) (d q : ℕ)
    (hp : ((d+(q+1)/2+18:ℕ):ℝ) ≤ Real.log (N.val:ℝ)) (E : Set (GaugeField (N*2))) :
    let μ := stripPath (weightLaw (wilsonFamily N β hw)) 1
    let Z := massPartition (opposite N) μ
    let m := ((N.val:ℝ)^(d+3))⁻¹
    let t := ((N.val:ℝ)^(d+(q+1)/2+4))⁻¹
    (∀ᵐ U ∂μ.restrict E, lowCount (opposite N) (fermionLinks U) (N.val^(2*d)) ≤ 1/2) →
    ((N.val:ℝ)^q)⁻¹ * zeroSector (opposite N) μ m ≤
      (∫ U in E, ‖gluinoIntegral (opposite N) (fermionLinks U) m 0‖ ∂μ) →
    2*t*_root_.deriv Z t ≤ Z t := by
  intro μ Z m t he hE
  let r := (q+1)/2
  let v := m / (64*(N.val:ℝ)^r)
  have hx : (256:ℝ) ≤ N.val := by exact_mod_cast (show 256 ≤ N.val by omega)
  have hx' : 0 < (N.val:ℝ) := by linarith only [hx]
  have ht : 0 < t := by unfold t; positivity
  have hv : 0 < v := by unfold v m; positivity
  have hh : 4*t ≤ v := by
    unfold t v m r
    rw [show d+(q+1)/2+4 = d+3+(q+1)/2+1 by omega,pow_succ _ (d+3+(q+1)/2),
      pow_add _ (d+3) ((q+1)/2)]
    field_simp
    linarith only [hx]
  have hr := weightLaw_regular (wilsonFamily N β hw)
  have hi : ∀ᵐ U ∂μ, Regular (fermionLinks U) := (stripPath_ae _ 1 _).mpr hr
  have h0 : 0 < Z 0 := stripPath_positive _ hr (weightLaw_vacuum _ (opposite N)) 1
  have hZ : Z v ≤ 19/10 * Z 0 :=
    (div_le_iff₀ h0).mp (strip_neutral_power hN β hw hn d q hp E he hE).1
  unfold Z
  rw [(massPartition_hasDerivAt _ hi ht).deriv,← massVacuum_eval _ hi ht.le]
  refine mass_slope_of_bound _ (massVacuum_nonneg _ hi) hv ht.le (B:=19/10)
    (by linarith only [hh,ht]) (by linarith only [hh,ht]) ?_
  rw [massVacuum_eval _ hi hv.le,massVacuum_eval _ hi le_rfl]
  exact hZ

end
end Paper.Reflection
