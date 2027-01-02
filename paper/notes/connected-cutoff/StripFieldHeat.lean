import StripPrediction
import StripWilson
import ParityUniform

/-! # A single comparison for the full physical paired test

The even and odd sectors are separated only to establish the sign of
the heat numerator. The comparison cost uses the whole coefficient sum
once on each side. This keeps cancellations between signed residuals.
-/
namespace Paper.Reflection
open Occupied MeasureTheory
open scoped ComplexOrder
attribute [local instance] componentOrder
noncomputable section
variable {N : ℕ+} {ι : Type*} (cut : Lattice N) (Z : Matrix Field Field ℂ)
    (s : Finset ι) (l : ι → List (Lattice N × Field))
    (c : ι → C(GaugeField (N*2), ℂ))

theorem gradedFieldProducts_bound {R m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hrow : ∀ z, ∑ i, ‖Z z i‖ ≤ R)
    (U : GaugeField (N*2)) (f : Grassmann N →ₗ[ℂ] ℂ) {M : ℝ}
    (hf : ∀ v : List (Component N), ‖f (word v)‖ ≤ (Real.sqrt m)⁻¹ ^ v.length * M) :
    ‖f (gradedFieldProductsPair cut Z s l c U)‖ ≤
      ((∑ i ∈ s, ‖c i (mirrorFineLinks U)‖ * (12 * R * m⁻¹)^(l i).length) *
       (∑ i ∈ s, ‖c i U‖ * (12 * R * m⁻¹)^(l i).length)) * M := by
  have h (b : Bool) : ‖YM.CF.Reflect.chord b‖ = 1 := by
    cases b <;> simp [YM.CF.Reflect.chord]
  rw [gradedFieldProductsPair,fieldSum,Finset.sum_mul,map_sum]
  conv_rhs => rw [Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum,map_sum]
  conv_rhs => rw [Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simp only [smul_mul_assoc,mul_smul_comm,map_smul,norm_smul,h,one_mul,norm_star]
  have hcross := fieldProducts_cross_bound cut Z hm hm1 hrow U f hf (l i) (l j)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcross (norm_nonneg (c i (mirrorFineLinks U))))
    (norm_nonneg (c j U))).trans_eq ?_
  ring

theorem gradedFieldProducts_cost {k e a d : ℕ} {A R m : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R)
    (hk : ∀ i ∈ s, (l i).length ≤ k)
    (hc : ∀ U, ∑ i ∈ s, ‖c i U‖ ≤ A * (N.val:ℝ)^e)
    (hrow : ∀ z, ∑ i, ‖Z z i‖ ≤ R * (N.val:ℝ)^a)
    (hm : 0 < m) (hm1 : m ≤ 1) (hd : m⁻¹ ≤ (N.val:ℝ)^d)
    (U : GaugeField (N*2)) (f : Grassmann N →ₗ[ℂ] ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ v : List (Component N), ‖f (word v)‖ ≤ (Real.sqrt m)⁻¹ ^ v.length * M) :
    ‖f (gradedFieldProductsPair cut Z s l c U)‖ ≤
      ((A*(12*R)^k)^2 * (N.val:ℝ)^(2*(e+(a+d)*k))) * M := by
  have hr := zero_lt_one.trans_le hR
  have hh := fieldSum_cost (a:=a) s l c hR hk hc hm hd
  refine (gradedFieldProducts_bound cut Z s l c hm hm1 hrow U f hf).trans
    (mul_le_mul_of_nonneg_right ?_ hM)
  refine (mul_le_mul (hh (mirrorFineLinks U)) (hh U)
    (Finset.sum_nonneg fun i _ => by positivity) (by positivity)).trans_eq ?_
  rw [two_mul,pow_add]
  ring

variable (hZ : ∀ z i : Field, ¬ (z.fermionic ↔ i.fermionic) → Z z i = 0)
    (hs : ∀ i ∈ s, ∀ p ∈ l i, (p.1 3).val < N.val/2)
    (hl : ∀ i ∈ s, ∀ U V : GaugeField (N*2),
      (∀ e ∈ boundaryEdges N ∪ positiveEdges N, U e = V e) → c i U = c i V)
    (hN : Even N.val) (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)

include hZ in
theorem gradedFieldProducts_heatMoment {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (hr : ∀ᵐ U ∂μ, Regular (fermionLinks U)) :
    heatMoment cut μ (gradedFieldProductsPair cut Z s l c) =
      heatMoment cut μ (fieldProductsPair cut Z (parityBlock s l false) l c false) +
      heatMoment cut μ (fieldProductsPair cut Z (parityBlock s l true) l c true) := by
  let F := fun b => fieldProductsPair cut Z (parityBlock s l b) l c b
  have hI (b : Bool) : Integrable (fun U => heatReading cut U (F b U)) μ :=
    heat_integrable cut hr (fieldProductsPair_tame cut Z _ l c b)
  unfold heatMoment
  rw [← integral_add (hI false) (hI true)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [heatReading,perturbed,F,gradedFieldProductsPair_berezin cut Z hZ,add_div,mul_add]

include hZ hs hl hN hw in
theorem gradedFieldProducts_heat_sign :
    let O := gradedFieldProductsPair cut Z s l c
    let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
    0 ≤ transferMoment cut β w O ∧
      ∀ U, 0 ≤ heatMoment cut (spliceLaw β U (frozenHalf U j) w) O := by
  intro O j
  let t := 8 * Real.log (N.val:ℝ)^2
  let μ := stripLaw cut t j (weightLaw (wilsonFamily N β hw))
  let F := fun b => fieldProductsPair cut Z (parityBlock s l b) l c b
  have hb (b : Bool) : 0 ≤ transferMoment cut β w (F b) ∧
      ∀ U, 0 ≤ heatMoment cut (spliceLaw β U (frozenHalf U j) w) (F b) := by
    have hsub : parityBlock s l b ⊆ s := fun _ hi => ((parityBlock_mem s l).mp hi).1
    have hh (i) (hi : i ∈ parityBlock s l b) := hs i (hsub hi)
    have hp (i) (hi : i ∈ parityBlock s l b) := ((parityBlock_mem s l).mp hi).2
    have hL (i) (hi : i ∈ parityBlock s l b) := hl i (hsub hi)
    refine ⟨transfer_field_products_nonneg cut Z _ l c b hZ hh hp hL hN β hw,?_⟩
    intro U
    exact splice_heat_nonneg β hw U (frozenHalf U j) cut hN (F b)
      (fieldProductsPair_continuous cut Z _ l c b)
      (fieldProductsBox Z (parityBlock s l b) l c U) (fieldProductsBox_hut Z _ l c b hZ hh hp U)
      (fieldProductsPair_splice cut Z _ l c b hh hL U) (frozenHalf_strip cut t j U)
  constructor
  · have he (X : GaugeField (N*2) → Grassmann N) :
        transferMoment cut β w X = (2:ℂ)^(6*N.val^4) * heatMoment cut μ X :=
      (thermal_integral cut β hw X hN).symm
    have hr := stripLaw_regular cut t j _ (weightLaw_regular (wilsonFamily N β hw))
    rw [he,gradedFieldProducts_heatMoment cut Z s l c hZ hr,mul_add,← he,← he]
    exact add_nonneg (hb false).1 (hb true).1
  · intro U
    haveI := spliceLaw_finite β hw U (frozenHalf U j)
    rw [gradedFieldProducts_heatMoment cut Z s l c hZ (spliceLaw_regular β hw U (frozenHalf U j))]
    exact add_nonneg ((hb false).2 U) ((hb true).2 U)

end
end Paper.Reflection
