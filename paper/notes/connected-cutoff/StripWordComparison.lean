import StripPrediction
import StripWilson
import WordMass

/-! # Two residuals for actual paired gluino words

Use the smaller comparison. The free nonnegative offsets permit dropping
every favorable real contribution from either signed residual.
-/
namespace Paper.Reflection
open Occupied MeasureTheory
open scoped ComplexOrder
attribute [local instance] componentOrder
noncomputable section

variable {N : ℕ+} {ι : Type*}

theorem strip_word_comparison (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w) (hN : Even N.val)
    (s : Finset ι) (l : ι → List (Component N)) (c : ι → C(GaugeField (N*2), ℂ)) (b : Bool)
    (hs : ∀ i ∈ s, ∀ v ∈ l i, v ∈ timeSide N)
    (hb : ∀ i ∈ s, decide ((l i).length % 2 = 1) = b)
    (hl : ∀ i ∈ s, ∀ U V : GaugeField (N*2),
      (∀ e ∈ boundaryEdges N ∪ positiveEdges N, U e = V e) → c i U = c i V)
    {m B : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hB : 0 ≤ B)
    (hc : ∀ U : GaugeField (N*2),
      (∑ i ∈ s, ‖c i (mirrorFineLinks U)‖ * (Real.sqrt m)⁻¹ ^ (l i).length) *
        (∑ i ∈ s, ‖c i U‖ * (Real.sqrt m)⁻¹ ^ (l i).length) ≤ B)
    (p d : ℕ) (hd : m⁻¹ ≤ (N.val:ℝ)^d)
    (hp : ((p+d+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ))
    {a r : ℂ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    let O := wordPair (opposite N) s l c b
    let μ := weightLaw (wilsonFamily N β hw)
    let Z := massPartition (opposite N) μ
    ∃ z : ℂ, 0 ≤ z ∧ ‖z - expectation β w O‖ ≤
      min ((Z m / Z 0) * (B * heatError N p + ‖stripMassResidual β hw O m + a‖))
        ((B * heatError N p * Z m + ‖stripMixed β hw O m + r‖) / Z 0) := by
  intro O μ Z
  let cut := opposite N
  have ht := wordPair_tame cut s l c b
  have hO (U : GaugeField (N*2)) (f : Grassmann N →ₗ[ℂ] ℂ) (M : ℝ) (hM : 0 ≤ M)
      (hf : ∀ v : List (Component N), ‖f (word v)‖ ≤ (Real.sqrt m)⁻¹ ^ v.length * M) :
      ‖f (O U)‖ ≤ B * M :=
    (wordPair_bound cut s l c b U f hf).trans (mul_le_mul_of_nonneg_right (hc U) hM)
  have h1 := strip_mass_wilson β hw O hN ht hm hm1 hB hO p d hd hp
    (physical_transfer_nonneg cut hN s l c b β hw hs hb hl) ha
  have h2 := strip_mixed_estimate β hw O hN ht (wordPair_continuous cut s l c b)
    (wordBox s l c) (wordBox_hut s l c b hs hb)
    (wordPair_splice cut s l c b (wordCoefficient_local s c hl))
    hm hm1 hB hO p d hd hp hr
  rcases le_total ((Z m / Z 0) * (B * heatError N p + ‖stripMassResidual β hw O m + a‖))
      ((B * heatError N p * Z m + ‖stripMixed β hw O m + r‖) / Z 0) with he|he
  · rwa [min_eq_left he]
  · rwa [min_eq_right he]

end
end Paper.Reflection
