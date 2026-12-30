import OriginalGroupedHistory851
import Mathlib.MeasureTheory.Function.L2Space

/-! Four positive paired source factors, one original measure and
normalizer. Two genuine Schwarz estimates turn the literal pointwise
grouped-Pfaffian majorant into the integrated sector estimate; no
product of independent gauge laws. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace Overlap.SeaMass.GroupedCharge

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem sqrt_mul_le_average {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x*y) ≤ (x+y)/2 := by
  have hxy := Real.sq_sqrt (mul_nonneg hx hy)
  have hn := Real.sqrt_nonneg (x*y)
  nlinarith [sq_nonneg (x-y)]

theorem integrable_sqrt_mul {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hnf : ∀ ω, 0 ≤ f ω) (hng : ∀ ω, 0 ≤ g ω) :
    Integrable (fun ω => Real.sqrt (f ω*g ω)) μ := by
  have h : Integrable (fun ω => (f ω+g ω)/2) μ := (hf.add hg).div_const _
  apply h.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable (hf.1.mul hg.1))
  filter_upwards with ω
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact sqrt_mul_le_average (hnf ω) (hng ω)

theorem sqrt_memLp {f : Ω → ℝ} (hf : Integrable f μ) (hn : ∀ ω, 0 ≤ f ω) :
    MemLp (fun ω => Real.sqrt (f ω)) 2 μ := by
  apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hf.1)).2
  convert hf using 1
  funext ω
  exact Real.sq_sqrt (hn ω)

theorem integral_sqrt_mul_le {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hnf : ∀ ω, 0 ≤ f ω) (hng : ∀ ω, 0 ≤ g ω) :
    (∫ ω, Real.sqrt (f ω*g ω) ∂μ) ≤
      Real.sqrt ((∫ ω, f ω ∂μ)*(∫ ω, g ω ∂μ)) := by
  have hp : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h₁ : MemLp (fun ω => Real.sqrt (f ω)) (ENNReal.ofReal 2) μ := by
    simpa using sqrt_memLp hf hnf
  have h₂ : MemLp (fun ω => Real.sqrt (g ω)) (ENNReal.ofReal 2) μ := by
    simpa using sqrt_memLp hg hng
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (Filter.Eventually.of_forall fun ω => Real.sqrt_nonneg (f ω))
    (Filter.Eventually.of_forall fun ω => Real.sqrt_nonneg (g ω)) h₁ h₂
  simp only [Real.rpow_two] at h
  have hleft : (∫ ω, Real.sqrt (f ω) * Real.sqrt (g ω) ∂μ) =
      ∫ ω, Real.sqrt (f ω*g ω) ∂μ := by
    apply integral_congr_ae
    filter_upwards with ω
    exact (Real.sqrt_mul (hnf ω) (g ω)).symm
  have hright₁ : (∫ ω, Real.sqrt (f ω)^2 ∂μ) = ∫ ω, f ω ∂μ := by
    apply integral_congr_ae
    filter_upwards with ω
    exact Real.sq_sqrt (hnf ω)
  have hright₂ : (∫ ω, Real.sqrt (g ω)^2 ∂μ) = ∫ ω, g ω ∂μ := by
    apply integral_congr_ae
    filter_upwards with ω
    exact Real.sq_sqrt (hng ω)
  rw [hleft,hright₁,hright₂, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (integral_nonneg hnf)] at h
  exact h

theorem root4_pair (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    root4 (a*b*c*d) = Real.sqrt (Real.sqrt (a*b) * Real.sqrt (c*d)) := by
  unfold root4
  rw [show a*b*c*d = (a*b)*(c*d) by ring, Real.sqrt_mul (mul_nonneg ha hb)]

theorem integrable_four_source {f g h k : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (hk : Integrable k μ)
    (hnf : ∀ ω, 0 ≤ f ω) (hng : ∀ ω, 0 ≤ g ω)
    (hnh : ∀ ω, 0 ≤ h ω) (hnk : ∀ ω, 0 ≤ k ω) :
    Integrable (fun ω => root4 (f ω*g ω*h ω*k ω)) μ := by
  have hi := integrable_sqrt_mul (integrable_sqrt_mul hf hg hnf hng)
    (integrable_sqrt_mul hh hk hnh hnk)
    (fun ω => Real.sqrt_nonneg _) (fun ω => Real.sqrt_nonneg _)
  convert hi using 1
  funext ω
  exact root4_pair _ _ _ _ (hnf ω) (hng ω)

theorem integral_four_source {f g h k : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (hk : Integrable k μ)
    (hnf : ∀ ω, 0 ≤ f ω) (hng : ∀ ω, 0 ≤ g ω)
    (hnh : ∀ ω, 0 ≤ h ω) (hnk : ∀ ω, 0 ≤ k ω) :
    (∫ ω, root4 (f ω*g ω*h ω*k ω) ∂μ)
      ≤ root4 ((∫ ω, f ω ∂μ)*(∫ ω, g ω ∂μ)*(∫ ω, h ω ∂μ)*(∫ ω, k ω ∂μ)) := by
  rw [show (fun ω => root4 (f ω*g ω*h ω*k ω)) =
    (fun ω => Real.sqrt (Real.sqrt (f ω*g ω) * Real.sqrt (h ω*k ω))) by
      funext ω; exact root4_pair _ _ _ _ (hnf ω) (hng ω)]
  rw [root4_pair _ _ _ _ (integral_nonneg hnf) (integral_nonneg hng)]
  refine (integral_sqrt_mul_le
    (integrable_sqrt_mul hf hg hnf hng) (integrable_sqrt_mul hh hk hnh hnk)
    (fun ω => Real.sqrt_nonneg _) (fun ω => Real.sqrt_nonneg _)).trans ?_
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (integral_sqrt_mul_le hf hg hnf hng)
    (integral_sqrt_mul_le hh hk hnh hnk) (integral_nonneg fun _ => Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

theorem root4_div {x y : ℝ} (hx : 0 ≤ x) :
    root4 (x/y) = root4 x / root4 y := by
  unfold root4
  rw [Real.sqrt_div hx, Real.sqrt_div (Real.sqrt_nonneg x)]

theorem root4_pow4 {x : ℝ} (hx : 0 ≤ x) : root4 (x^4) = x := by
  unfold root4
  rw [show x^4 = (x^2)^2 by ring, Real.sqrt_sq (sq_nonneg x), Real.sqrt_sq hx]

theorem normalized_root4_product (a b c d Z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hZ : 0 < Z) :
    root4 ((a/Z)*(b/Z)*(c/Z)*(d/Z)) = root4 (a*b*c*d)/Z := by
  rw [show (a/Z)*(b/Z)*(c/Z)*(d/Z) = (a*b*c*d)/(Z^4) by
        field_simp
      ,root4_div (by positivity),root4_pow4 hZ.le]

/-- Exact integrated bound from one pointwise four-source grouped majorant
on the actual sector and one bare measure. -/
theorem sector_holder_of_pointwise (Q : Ω → ℤ) (P : Fin 4 → Ω → ℝ)
    (G : Ω → ℝ) (q : ℤ) (Z K : ℝ)
    (hZ : 0 < Z) (hK : 0 ≤ K)
    (hP : ∀ j ω, 0 ≤ P j ω)
    (hI : ∀ j, Integrable (fun ω => if Q ω=q then P j ω else 0) μ)
    (hGI : Integrable (fun ω => if Q ω=q then G ω else 0) μ)
    (hPoint : ∀ ω, Q ω=q → G ω ≤ K * root4 (P 0 ω*P 1 ω*P 2 ω*P 3 ω)) :
    sectorSource μ Q G Z q ≤ K*root4 (sectorSource μ Q (P 0) Z q *
      sectorSource μ Q (P 1) Z q * sectorSource μ Q (P 2) Z q *
      sectorSource μ Q (P 3) Z q) := by
  let f (j : Fin 4) (ω : Ω) := if Q ω=q then P j ω else 0
  have hnon (j : Fin 4) (ω : Ω) : 0 ≤ f j ω := by
    unfold f; split <;> simp_all
  have hFour := integral_four_source (hI 0) (hI 1) (hI 2) (hI 3)
    (hnon 0) (hnon 1) (hnon 2) (hnon 3)
  have hInt := integrable_four_source (hI 0) (hI 1) (hI 2) (hI 3)
    (hnon 0) (hnon 1) (hnon 2) (hnon 3)
  have hfirst :
      (∫ ω, if Q ω=q then G ω else 0 ∂μ) ≤
        K * ∫ ω, root4 (f 0 ω*f 1 ω*f 2 ω*f 3 ω) ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono hGI (hInt.const_mul K)
    intro ω
    by_cases hq : Q ω=q
    · simpa [f,hq] using hPoint ω hq
    · simp [hq,root4]
  have hb := hfirst.trans (mul_le_mul_of_nonneg_left hFour hK)
  unfold sectorSource
  change (∫ ω, if Q ω=q then G ω else 0 ∂μ)/Z ≤ K*root4
    (((∫ ω, f 0 ω ∂μ)/Z)*((∫ ω, f 1 ω ∂μ)/Z)*
      ((∫ ω, f 2 ω ∂μ)/Z)*((∫ ω, f 3 ω ∂μ)/Z))
  rw [normalized_root4_product _ _ _ _ Z (integral_nonneg (hnon 0))
    (integral_nonneg (hnon 1)) (integral_nonneg (hnon 2)) (integral_nonneg (hnon 3)) hZ,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hb hZ.le

#print axioms Overlap.SeaMass.GroupedCharge.integrable_sqrt_mul
#print axioms Overlap.SeaMass.GroupedCharge.integral_sqrt_mul_le
#print axioms Overlap.SeaMass.GroupedCharge.integrable_four_source
#print axioms Overlap.SeaMass.GroupedCharge.integral_four_source
#print axioms Overlap.SeaMass.GroupedCharge.normalized_root4_product
#print axioms Overlap.SeaMass.GroupedCharge.sector_holder_of_pointwise
end Overlap.SeaMass.GroupedCharge
