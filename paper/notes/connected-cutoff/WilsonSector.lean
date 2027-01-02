import TwistedPlane
import TwistLaw
import StripFlow
import MassOverlap

/-! # Zero-index probability for the actual strip-weighted Wilson family

All estimates use the massive normalization. The zero-mass partition
enters only through its strict positivity at the given volume.
-/
set_option maxHeartbeats 950000
set_option maxRecDepth 6000
namespace Paper.Reflection
open Occupied MeasureTheory
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+}

theorem wilson_zero_sector (cut : Lattice N) (hN : Even N.val) (β : ℝ)
    {w : SU2 → ℝ} (hw : IsCutoff w)
    {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (b : ℕ) (hb : (m/2)⁻¹ ≤ (N.val:ℝ)^b)
    (hn : 393372 ≤ N.val) (hp : ((5+b+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ)) :
    let u := 8 * Real.log (N.val:ℝ)^2
    let k := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
    let μ := stripLaw cut u k (weightLaw (wilsonFamily N β hw))
    1/(2*(((6*N.val^4:ℕ):ℝ)+1)) ≤ zeroSector cut μ m / massPartition cut μ m := by
  intro u k μ
  have hr := stripLaw_regular cut u k _ (weightLaw_regular (wilsonFamily N β hw))
  have h0 := strip_weightLaw_vacuum (wilsonFamily N β hw) cut u k
  have hz := h0.trans_le (massPartition_ge_zero_mass cut hr hm.le)
  refine angular_heat_probability cut hr hm hm1 b hb hn hp hz ?_
  intro θ
  let z := polarMass m θ
  have hx := heatMoment_vacuum_pos cut hr h0
  have he : 0 ≤ heatMoment cut μ (fun _ => twistedInsertion N z) /
      heatMoment cut μ (fun _ => 1) := twisted_heat_nonneg cut hN (z/(1-z)) β hw
  have ht := mul_nonneg he hx.le
  rw [div_mul_cancel₀ _ hx.ne'] at ht
  exact (Complex.nonneg_iff.mp ht).1

theorem strip_zero_sector (hN : Even N.val) (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    {m : ℝ} (hm : 0 < m) (hm1 : m < 1)
    (b : ℕ) (hb : (m/2)⁻¹ ≤ (N.val:ℝ)^b)
    (hn : 393372 ≤ N.val) (hp : ((b+14:ℕ):ℝ) ≤ Real.log (N.val:ℝ)) :
    let μ := stripPath (weightLaw (wilsonFamily N β hw)) 1
    1/(12*(N.val:ℝ)^4+2) ≤ zeroSector (opposite N) μ m / massPartition (opposite N) μ m := by
  have he := wilson_zero_sector (opposite N) hN β hw hm hm1 b hb hn
    (by rwa [show 5+b+9 = b+14 by omega])
  dsimp only
  rw [stripPath_one]
  refine le_trans (le_of_eq ?_) he
  push_cast
  ring

end
end Paper.Reflection
