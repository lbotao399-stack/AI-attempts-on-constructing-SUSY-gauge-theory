import StripFieldHeat

/-! # Original-law estimates for full field-product families

For the graded pair, cost and residual both use the unsplit test.
A nonnegative shift is allowed separately for each prediction.
-/
namespace Paper.Reflection
open Occupied MeasureTheory
open scoped ComplexOrder
attribute [local instance] componentOrder
noncomputable section

variable {N : ℕ+} (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (O : GaugeField (N*2) → Grassmann N)

def fieldStripResidual (m : ℝ) (u v : ℂ) : ℝ :=
  let V := massPartition (opposite N) (weightLaw (wilsonFamily N β hw))
  min ((V m / V 0) * ‖stripMassResidual β hw O m + u‖)
    (‖stripMixed β hw O m + v‖ / V 0)

theorem strip_heat_signs (hN : Even N.val) (ht : Tame O)
    {m B : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hB : 0 ≤ B)
    (hO : ∀ U : GaugeField (N*2), ∀ f : Grassmann N →ₗ[ℂ] ℂ, ∀ M : ℝ, 0 ≤ M →
      (∀ l : List (Component N), ‖f (word l)‖ ≤ (Real.sqrt m)⁻¹ ^ l.length * M) →
        ‖f (O U)‖ ≤ B * M)
    (p d : ℕ) (hd : m⁻¹ ≤ (N.val:ℝ)^d)
    (hp : ((p+d+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ))
    (hpos : let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
            0 ≤ transferMoment (opposite N) β w O ∧
              ∀ U, 0 ≤ heatMoment (opposite N) (spliceLaw β U (frozenHalf U j) w) O)
    {u v : ℂ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let V := massPartition (opposite N) (weightLaw (wilsonFamily N β hw))
    ∃ z : ℂ, 0 ≤ z ∧ ‖z - expectation β w O‖ ≤
      (V m / V 0) * (B * heatError N p) + fieldStripResidual β hw O m u v := by
  intro V
  unfold fieldStripResidual
  dsimp only
  rcases le_total ((V m / V 0) * ‖stripMassResidual β hw O m + u‖)
      (‖stripMixed β hw O m + v‖ / V 0) with h|h
  · rw [min_eq_left h,← mul_add]
    exact strip_mass_wilson β hw O hN ht hm hm1 hB hO p d hd hp hpos.1 hu
  rw [min_eq_right h,div_mul_eq_mul_div,← add_div,mul_comm (V m)]
  let cut := opposite N
  let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
  have ha := stripDiagonal_measurable β hw cut O ht hm.le hm1
  have hg : Measurable (stripPrediction β O w m) :=
    (ha.add (ha.comp (mirrorFineLinks_continuous N).measurable)).div_const _
  have hs (U : GaugeField (N*2)) :
      ∃ z : ℂ, 0 ≤ z ∧ ‖z - stripDiagonal β cut O w m U‖ ≤ B * heatError N p := by
    haveI := spliceLaw_finite β hw U (frozenHalf U j)
    exact strip_mass_sign cut (spliceLaw_regular β hw U (frozenHalf U j))
      O ht hm hm1 hB hO p d hd hp (hpos.2 U)
  have hr := weightLaw_regular (wilsonFamily N β hw)
  rw [weightLaw_expectation β hw O]
  exact strip_fold_estimate (weightLaw_vacuum (wilsonFamily N β hw) cut)
    (fun _ => norm_nonneg _) (gluino_mass_integrable cut hr m).norm (amplitude_integrable cut hr ht)
    hg (stripPrediction_bound β hw O ht hm hm1 hB hO)
    (fun U => strip_half_sign (hs U) (hs (mirrorFineLinks U))) hv

variable {ι : Type*} (Z : Matrix Field Field ℂ)
    (s : Finset ι) (l : ι → List (Lattice N × Field)) (c : ι → C(GaugeField (N*2), ℂ))

theorem gradedFieldProducts_fixed_parity (b : Bool)
    (hb : ∀ i ∈ s, productParity (l i) = b) :
    gradedFieldProductsPair (opposite N) Z s l c =
      fieldProductsPair (opposite N) Z s l c b := by
  funext U
  rw [gradedFieldProductsPair,fieldProductsPair,← smul_mul_assoc,reflectedFieldSum,Finset.smul_sum]
  apply congrArg (· * fieldSum Z s l c U)
  exact Finset.sum_congr rfl fun i hi => by rw [hb i hi]

theorem gradedFieldProducts_strip (hN : Even N.val)
    {k e a d : ℕ} {A R m : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R)
    (hk : ∀ i ∈ s, (l i).length ≤ k)
    (hc : ∀ U, ∑ i ∈ s, ‖c i U‖ ≤ A * (N.val:ℝ)^e)
    (hrow : ∀ z, ∑ i, ‖Z z i‖ ≤ R * (N.val:ℝ)^a)
    (hm : 0 < m) (hm1 : m ≤ 1) (hd : m⁻¹ ≤ (N.val:ℝ)^d)
    (hZ : ∀ z i : Field, ¬ (z.fermionic ↔ i.fermionic) → Z z i = 0)
    (hs : ∀ i ∈ s, ∀ p ∈ l i, (p.1 3).val < N.val/2)
    (hl : ∀ i ∈ s, ∀ U V : GaugeField (N*2),
      (∀ e ∈ boundaryEdges N ∪ positiveEdges N, U e = V e) → c i U = c i V)
    {p : ℕ} (hp : ((p+d+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ))
    {u v : ℂ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let O := gradedFieldProductsPair (opposite N) Z s l c
    let V := massPartition (opposite N) (weightLaw (wilsonFamily N β hw))
    ∃ z : ℂ, 0 ≤ z ∧ ‖z - expectation β w O‖ ≤ (V m / V 0) *
      (((A*(12*R)^k)^2 * (N.val:ℝ)^(2*(e+(a+d)*k))) * heatError N p) +
      fieldStripResidual β hw O m u v := by
  intro X V
  exact strip_heat_signs β hw X hN (gradedFieldProductsPair_tame (opposite N) Z s l c)
    hm hm1 (by positivity)
    (gradedFieldProducts_cost (opposite N) Z s l c hA hR hk hc hrow hm hm1 hd)
    p d hd hp (gradedFieldProducts_heat_sign (opposite N) Z s l c hZ hs hl hN β hw)
    hu hv

end
end Paper.Reflection
