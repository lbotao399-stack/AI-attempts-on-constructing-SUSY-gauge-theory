import SeaSharp
import SeaEnergy

/-! Uniform pointwise cost and one integrated change from the true
inverse-row second moments. Neither independent rows nor independent
heights of the spectrum as random variables are required. -/

noncomputable section
open scoped Matrix
open MeasureTheory Finset Overlap.SeaMass XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1400000

theorem positions {δ : Type*} (d : ℕ) (p : Plan d) (f : Fin (2*d) → δ) (i : Fin d) :
    ∃ v u : δ, (∀ X : δ → δ → ℂ, entries d p f X i = X v u) ∨
      (∀ X : δ → δ → ℂ, entries d p f X i = -X v u) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · cases h : p.1 with
      | none =>
        exact ⟨finalRow (k := 2*d) f, penultimate (k := 2*d) f,
          .inl fun X => by simp [entries,h,line]⟩
      | some j =>
        exact ⟨finalRow (k := 2*d) f, leading f j,
          .inr fun X => by simp [entries,h,line]⟩
    · simp only [entries,Fin.cases_succ]
      exact ih p.2 _ j

variable {Ω : Type*} [MeasurableSpace Ω]

theorem paired_mean (ν : Measure Ω) [IsProbabilityMeasure ν]
    (P F G : Ω → ℝ) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 < M)
    (hi : AEStronglyMeasurable P ν)
    (h : ∀ᵐ ω ∂ν, 0 ≤ P ω ∧ P ω ≤ R * (F ω + G ω))
    (hf : Integrable (fun ω => F ω ^ 2) ν) (hg : Integrable (fun ω => G ω ^ 2) ν)
    (hF : (∫ ω, F ω ^ 2 ∂ν) ≤ M^2) (hG : (∫ ω, G ω ^ 2 ∂ν) ≤ M^2) :
    Integrable P ν ∧ (∫ ω, P ω ∂ν) ≤ 2 * R * M := by
  let A := fun ω => R * (F ω ^ 2 + G ω ^ 2 + 2 * M ^ 2) / (2*M)
  have hC : Integrable (fun _ : Ω => 2 * M ^ 2) ν := integrable_const _
  have hA : Integrable A ν := (((hf.add hg).add hC).const_mul R).div_const _
  have h1 : ∀ᵐ ω ∂ν, ‖P ω‖ ≤ A ω := by
    filter_upwards [h] with ω hw
    rw [Real.norm_eq_abs,abs_of_nonneg hw.1]
    refine hw.2.trans ?_
    apply (le_div_iff₀ (by positivity : 0 < 2*M)).mpr
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hR
    nlinarith [sq_nonneg (F ω-M),sq_nonneg (G ω-M)]
  have hP := hA.mono' hi h1
  refine ⟨hP,(integral_mono_ae hP hA ?_).trans ?_⟩
  · filter_upwards [h1] with ω hw
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hw)
  · unfold A
    erw [integral_div,integral_const_mul,integral_add (hf.add hg) hC,
      integral_add hf hg,integral_const,measureReal_univ_eq_one,one_smul]
    apply (div_le_iff₀ (by positivity : 0 < 2*M)).mpr
    calc
      _ ≤ R * (M^2+M^2+2*M^2) := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hF hG) le_rfl) hR
      _ = _ := by ring

variable (s : ActualU1ResidualStage) (μ : Measure Ω)
  (links : Ω → s.reference.gaugeConfig) (d : ℕ)
  (z z' : Ω → Fin (2*d) → s.reference.slots → ℂ)

def rowDifference (j : Fin (2*d)) (ω : Ω) : ℝ :=
  rowSize ((z ω j-z' ω j) ᵥ* (s.D (links ω))⁻¹)

omit [MeasurableSpace Ω] in
theorem signed_cap (hr : 0 < s.rho) (p : Plan d)
    (ω : Ω) (ha : gaugeDensity s.reference.beta (links ω) ≠ 0)
    {R : ℝ} (hz : ∀ j, rowSize (z ω j) ≤ R) (i : Fin d) :
    (∑ c ∈ heights (links ω), ‖signedBin s links d z p ω i c‖) ≤ R^2 / s.mass := by
  have hm := residual_mass_pos s hr
  obtain ⟨v,u,h⟩ := positions d p id i
  have b : (∑ c ∈ heights (links ω), ‖binPair (links ω) s.mass c (z ω v) (z ω u)‖)
      ≤ R^2 / s.mass := by
    refine (raw_cap _ _ _ ha hm s.mass_le_one _ _).trans ?_
    rw [sq]
    exact div_le_div_of_nonneg_right (mul_le_mul (hz v) (hz u) (size_nonneg _)
      ((size_nonneg _).trans (hz v))) hm.le
  rcases h with h|h <;> simpa only [signedBin,h,norm_neg] using b

theorem signed_change (hl : Measurable links)
    (hp : Measure.map links μ = linkMeasure s.reference.geometry.n) (hr : 0 < s.rho)
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 < M)
    (hz : ∀ ω, gaugeDensity s.reference.beta (links ω) ≠ 0 → ∀ j,
      rowSize (z ω j) ≤ R ∧ rowSize (z' ω j) ≤ R)
    (hi : ∀ j, Integrable (fun ω => rowDifference s links d z z' j ω ^ 2)
      (sea s.reference μ links s.mass))
    (he : ∀ j, (∫ ω, rowDifference s links d z z' j ω ^ 2
      ∂sea s.reference μ links s.mass) ≤ M^2)
    (p : Plan d) (i : Fin d)
    (hm : AEStronglyMeasurable (fun ω => price (heights (links ω))
      (signedBin s links d z p ω) (signedBin s links d z' p ω) i)
      (sea s.reference μ links s.mass)) :
    Integrable (fun ω => price (heights (links ω))
      (signedBin s links d z p ω) (signedBin s links d z' p ω) i)
      (sea s.reference μ links s.mass) ∧
    (∫ ω, price (heights (links ω)) (signedBin s links d z p ω) (signedBin s links d z' p ω) i
      ∂sea s.reference μ links s.mass) ≤ 2 * R * M := by
  letI := stage_probability s μ links hl hp hr
  obtain ⟨v,u,h⟩ := positions d p id i
  refine paired_mean _ _ _ _ hR hM hm ?_ (hi v) (hi u) (he v) (he u)
  filter_upwards [stage_admitted s μ links hl] with ω ha
  refine ⟨sum_nonneg fun _ _ => norm_nonneg _,?_⟩
  have b := raw_change _ _ _ ha (residual_mass_pos s hr) (z ω v) (z ω u) (z' ω v) (z' ω u)
  have bb := b.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hz ω ha u).1 (size_nonneg _))
    (mul_le_mul_of_nonneg_left (hz ω ha v).2 (size_nonneg _)))
  rw [mul_comm R,add_mul]
  rcases h with h|h
  · simpa only [price,signedBin,h,rowDifference,ActualU1ResidualStage.D] using bb
  · simp only [price,signedBin,h,neg_sub_neg]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) bb
    intro c _
    exact norm_sub_rev _ _

#print axioms XuGap.PositiveHistory.positions
#print axioms XuGap.PositiveHistory.paired_mean
#print axioms XuGap.PositiveHistory.signed_cap
#print axioms XuGap.PositiveHistory.signed_change

end XuGap.PositiveHistory
