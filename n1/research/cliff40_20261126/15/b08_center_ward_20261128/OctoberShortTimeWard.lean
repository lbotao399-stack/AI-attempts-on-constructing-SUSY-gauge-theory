-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery

open MeasureTheory YM YM.RG YM.Lattice YM.Wilson

/-- Integrate a polynomial remainder against the complete positive transfer
measure.  The upper moment pays for transitions on the reverse thermal arc. -/
theorem transfer_moment_enclosure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Y : X → ℝ) (n H : ℕ) (P : ℝ → ℝ) (ε : ℝ)
    (hn : Integrable (fun x => Y x ^ n) μ)
    (hp : Integrable (fun x => P (Y x)) μ)
    (hh : Integrable (fun x => 1 + Y x ^ H) μ)
    (tail : ∀ x, |Y x ^ n - P (Y x)| ≤ ε * (1 + Y x ^ H)) :
    |(∫ x, Y x ^ n ∂μ) - ∫ x, P (Y x) ∂μ| ≤ ε * ∫ x, 1 + Y x ^ H ∂μ := by
  rw [← integral_sub hn hp, ← integral_const_mul]
  apply le_trans abs_integral_le_integral_abs
  exact integral_mono (hn.sub hp).abs (hh.const_mul ε) tail

/-- A signed linear combination of short-gap independent-history products
with a certified margin proves the sign of the target after an October step.
The four marked rows include the vacuum/cofactor normalization. -/
theorem short_pair_sign {c f : Side} {G : Gauge} {ι : Type*}
    (T : StepData c f) (β : ℝ) (h : T.IsKernel β G)
    (a b u v : Config G f → ℝ)
    (ha : Integrable a (prior G f)) (hb : Integrable b (prior G f))
    (hu : Integrable u (prior G f)) (hv : Integrable v (prior G f))
    (s : Finset ι) (w left right : ι → ℝ) (ε : ℝ)
    (bound : |((∫ U, a U ∂prior G f)*(∫ U, b U ∂prior G f) -
        (∫ U, u U ∂prior G f)*(∫ U, v U ∂prior G f)) -
        ∑ i ∈ s, w i * (left i * right i)| ≤ ε)
    (margin : ε < ∑ i ∈ s, w i * (left i * right i)) :
    0 < ∫ V : Config G c × Config G c,
        T.push β a V.1 * T.push β b V.2 - T.push β u V.1 * T.push β v V.2
          ∂(prior G c).prod (prior G c) := by
  letI : IsProbabilityMeasure (prior G c) := by infer_instance
  letI : IsFiniteMeasure (prior G c) := by infer_instance
  letI : SigmaFinite (prior G c) := IsFiniteMeasure.toSigmaFinite _
  rw [integral_sub ((T.push_integrable h _ ha).mul_prod (T.push_integrable h _ hb))
      ((T.push_integrable h _ hu).mul_prod (T.push_integrable h _ hv))]
  rw [integral_prod_mul, integral_prod_mul, T.push_integral h _ ha,
      T.push_integral h _ hb, T.push_integral h _ hu, T.push_integral h _ hv]
  linarith only [(abs_le.mp bound).1, margin]

#print axioms transfer_moment_enclosure
#print axioms short_pair_sign
end OctoberRecovery
