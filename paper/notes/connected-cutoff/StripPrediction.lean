import StripDiagonal

/-! # A comparison on the original law with the signed two-half residual

Only links used by the strip and the shared boundary enter each diagonal
prediction. Each half is completed independently with fresh Haar links.
All factors outside the diagonal predictions use the original Wilson law.
-/
namespace Paper.Reflection
open Matrix Occupied YM.CF YM.CF.Fock YM.CF.Reflect MeasureTheory
open scoped Matrix.Norms.L2Operator BoundedContinuousFunction ComplexOrder
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section

variable {N : ℕ+} (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (O : GaugeField (N*2) → Grassmann N)

def stripPrediction (w : SU2 → ℝ) (m : ℝ) (U : GaugeField (N*2)) : ℂ :=
  (stripDiagonal β (Paper.opposite N) O w m U +
   stripDiagonal β (Paper.opposite N) O w m (mirrorFineLinks U))/2

def stripMixed (m : ℝ) : ℂ :=
  ∫ U, (‖gluinoIntegral (Paper.opposite N) (fermionLinks U) m 0‖:ℂ) *
    stripPrediction β O w m U - amplitude (Paper.opposite N) (fermionLinks U) (O U)
    ∂weightLaw (wilsonFamily N β hw)

variable (hN : Even N.val) (ht : Tame O)
    (hc : Continuous fun U => rawSource (physicalJ N) (physicalJ_skew N) (O U))
    {b : Bool}
    (F : GaugeField (N*2) → CBox (GaugeField (N*2)) (Component N))
    (hF : ∀ G, Hut (timeSide N) b (F G))
    (hpair : ∀ G X Y, rawSource (physicalJ N) (physicalJ_skew N) (O (splice G X Y)) =
      chord b • (theta (reflectionUnit (Paper.opposite N)) (F G Y) * F G X))
    {m B : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hB : 0 ≤ B)
    (hO : ∀ U : GaugeField (N*2), ∀ f : Grassmann N →ₗ[ℂ] ℂ, ∀ M : ℝ, 0 ≤ M →
      (∀ l : List (Component N), ‖f (word l)‖ ≤ (Real.sqrt m)⁻¹ ^ l.length * M) →
        ‖f (O U)‖ ≤ B * M)
    (p d : ℕ) (hd : m⁻¹ ≤ (N.val:ℝ)^d)
    (hp : ((p+d+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ))

include hw ht hm hm1 hB hO in
theorem stripPrediction_bound (U : GaugeField (N*2)) :
    ‖stripPrediction β O w m U‖ ≤ B := by
  let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
  have hb (V : GaugeField (N*2)) : ‖stripDiagonal β (Paper.opposite N) O w m V‖ ≤ B := by
    haveI := spliceLaw_finite β hw V (frozenHalf V j)
    exact strip_ratio_bound hB (integral_nonneg fun _ => norm_nonneg _)
      (strip_mark_base_bound (Paper.opposite N) (spliceLaw_regular β hw V (frozenHalf V j))
        O ht hm hm1 hO)
  exact strip_half_sum (hb U) (hb (mirrorFineLinks U))

include hw hN ht hc hF hpair hm hm1 hB hO hd hp

theorem stripPrediction_sign (U : GaugeField (N*2)) :
    ∃ z : ℂ, 0 ≤ z ∧ ‖z - stripPrediction β O w m U‖ ≤ B * heatError N p := by
  let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
  let t := 8 * Real.log (N.val:ℝ)^2
  let cut := Paper.opposite N
  have hs (V : GaugeField (N*2)) :
      ∃ z : ℂ, 0 ≤ z ∧ ‖z - stripDiagonal β cut O w m V‖ ≤ B * heatError N p := by
    haveI := spliceLaw_finite β hw V (frozenHalf V j)
    exact strip_mass_sign cut (spliceLaw_regular β hw V (frozenHalf V j))
      O ht hm hm1 hB hO p d hd hp
      (splice_heat_nonneg β hw V (frozenHalf V j) cut hN O hc (F V) (hF V) (hpair V)
        (frozenHalf_strip cut t j V))
  exact strip_half_sign (hs U) (hs (mirrorFineLinks U))

theorem strip_mixed_estimate {s : ℂ} (hs : 0 ≤ s) :
    let μ := weightLaw (wilsonFamily N β hw)
    let Z := massPartition (Paper.opposite N) μ
    ∃ z : ℂ, 0 ≤ z ∧ ‖z - expectation β w O‖ ≤
      (B * heatError N p * Z m + ‖stripMixed β hw O m + s‖) / Z 0 := by
  intro μ Z
  let cut := Paper.opposite N
  have hr := weightLaw_regular (wilsonFamily N β hw)
  have h0 := weightLaw_vacuum (wilsonFamily N β hw) cut
  have ha := stripDiagonal_measurable β hw cut O ht hm.le hm1
  have hg : Measurable (stripPrediction β O w m) :=
    (ha.add (ha.comp (mirrorFineLinks_continuous N).measurable)).div_const _
  rw [weightLaw_expectation β hw O]
  exact strip_fold_estimate h0 (fun _ => norm_nonneg _)
    (gluino_mass_integrable cut hr m).norm (amplitude_integrable cut hr ht)
    hg (stripPrediction_bound β hw O ht hm hm1 hB hO)
    (stripPrediction_sign β hw O hN ht hc F hF hpair hm hm1 hB hO p d hd hp) hs

end
end Paper.Reflection
