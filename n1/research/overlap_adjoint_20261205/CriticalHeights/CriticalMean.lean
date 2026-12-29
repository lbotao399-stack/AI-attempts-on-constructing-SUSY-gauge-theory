import CriticalCells

/-! A second moment at each original position suffices. Neither a
product of independent histories nor higher moments enter the proof. -/

noncomputable section
open MeasureTheory Finset
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1300000

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The finite set specifies the possible choices of two exempt lines. -/
theorem two_mean (ν : Measure Ω) (I : Finset (Fin d × Fin d))
    (P : Ω → ℝ) (F : Fin d → Ω → ℝ) {R E : ℝ} (hR : 0 ≤ R)
    (hm : AEStronglyMeasurable P ν)
    (hf : ∀ i, Integrable (fun ω => F i ω ^ 2) ν)
    (he : ∀ i, (∫ ω, F i ω ^ 2 ∂ν) ≤ E)
    (hp : ∀ᵐ ω ∂ν, 0 ≤ P ω ∧ P ω ≤ R * ∑ e ∈ I, F e.1 ω * F e.2 ω) :
    Integrable P ν ∧ (∫ ω, P ω ∂ν) ≤ R * (I.card * E) := by
  let A := fun (e : Fin d × Fin d) (ω : Ω) => (F e.1 ω ^ 2 + F e.2 ω ^ 2) / 2
  have hA (e) : Integrable (A e) ν := ((hf e.1).add (hf e.2)).div_const _
  have hB (e) : (∫ ω, A e ω ∂ν) ≤ E := by
    unfold A
    rw [integral_div,integral_add (hf e.1) (hf e.2)]
    linarith [he e.1,he e.2]
  have hu := (integrable_finset_sum I (fun e _ => hA e)).const_mul R
  have bound : ∀ᵐ ω ∂ν, ‖P ω‖ ≤ R * ∑ e ∈ I, A e ω := by
    filter_upwards [hp] with ω h
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    refine h.2.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) hR)
    intro e _
    unfold A
    nlinarith [sq_nonneg (F e.1 ω - F e.2 ω)]
  have hP := hu.mono' hm bound
  refine ⟨hP,(integral_mono_ae hP hu ?_).trans ?_⟩
  · filter_upwards [bound] with ω h
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h)
  · rw [integral_const_mul,integral_finset_sum I (fun e _ => hA e)]
    apply mul_le_mul_of_nonneg_left _ hR
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s := I) fun e _ => hB e)

/-- A quantitative probability gain when just one line is uncontrolled.
The mask may be concentrated on an event selected on the same draw. -/
theorem one_event (ν : Measure Ω) (P F G : Ω → ℝ) {R M δ : ℝ} (hR : 0 ≤ R)
    (hM : 0 < M) (hd : 0 < δ)
    (hm : AEStronglyMeasurable P ν)
    (hf : Integrable (fun ω => F ω ^ 2) ν)
    (hg : Integrable (fun ω => G ω ^ 2) ν)
    (he : (∫ ω, F ω ^ 2 ∂ν) ≤ M^2)
    (hd' : (∫ ω, G ω ^ 2 ∂ν) ≤ δ^2)
    (hp : ∀ᵐ ω ∂ν, 0 ≤ P ω ∧ P ω ≤ R * (F ω * G ω)) :
    Integrable P ν ∧ (∫ ω, P ω ∂ν) ≤ R * (M * δ) := by
  have hu := square_mean ν P (fun ω => F ω / M) (fun ω => G ω / δ)
    (R := R * (M * δ)) (E := 1) (by positivity) hm
  have hx : ∀ᵐ ω ∂ν, 0 ≤ P ω ∧ P ω ≤ R * (M * δ) * (F ω / M * (G ω / δ)) := by
    filter_upwards [hp] with ω h
    exact ⟨h.1,h.2.trans_eq (by field_simp; ring)⟩
  have a := hf.div_const (M^2)
  have b := hg.div_const (δ^2)
  have ha : (∫ ω, F ω ^ 2 / M^2 ∂ν) ≤ 1 := by
    rw [integral_div]
    exact (div_le_one (by positivity : 0 < M^2)).mpr he
  have hb : (∫ ω, G ω ^ 2 / δ^2 ∂ν) ≤ 1 := by
    rw [integral_div]
    exact (div_le_one (by positivity : 0 < δ^2)).mpr hd'
  simp only [div_pow,mul_one] at hu
  exact hu hx a b ha hb

#print axioms XuGap.PositiveHistory.two_mean
#print axioms XuGap.PositiveHistory.one_event

end XuGap.PositiveHistory
