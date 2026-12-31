import ChargeLimit.PlaquetteContract
import ChargeLimit.ContactSmooth

/-! Finite superpositions may be taken through the signed integral.
This uses absolute integrability of each actual summand. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}


theorem superpose {ι : Type} [Fintype ι] (β : ℝ) (hc : IsCutoff c)
    (z : ι → ℂ) {O : ι → GaugeField (N*2) → Grassmann N} (ho : ∀ i, Smooth (O i)) :
    expectation β c (fun U => ∑ i, z i • O i U) =
      ∑ i, z i * expectation β c (O i) := by
  have he (U : GaugeField (N*2)) :
      weighted β c (fun V => ∑ i, z i • O i V) U =
      ∑ i, z i * weighted β c (O i) U := by
    change (wilsonWeight β c U : ℂ) * reading (opposite N) (fermionLinks U)
      (∑ i, z i • O i U) = _
    rw [read_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [read_smul,mul_left_comm]; rfl
  let d := latticeIntegral (N:=N) β c (fun _ => 1)
  change (∫ U, weighted β c (fun V => ∑ i, z i • O i V) U ∂gaugeMeasure (N*2))/d =
    ∑ i, z i * ((∫ U, weighted β c (O i) U ∂gaugeMeasure (N*2))/d)
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (smooth_integrable β hc (ho i)).const_mul _),
    Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,mul_div_assoc]

end ChargeLimit.Plaquette
