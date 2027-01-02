import TwistedGram
import MinorGrade
import MinorReading

/-! # A twisted Gaussian minor is bounded by the ordinary massive vacuum

The Gram matrix in the shifted Gaussian need not be a contraction. The
two chiral phases are conjugate, so scaling its Gram matrix by |1-z|²
recovers the full massive Gram matrix. -/
set_option maxHeartbeats 750000
namespace Paper.Occupied
open Matrix YM.CF YM.CF.Fock
open scoped MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section

section Grade
variable {n : Type*} [LinearOrder n] [Fintype n]

private theorem twisted_product (d : n → ℝ) (m c : ℝ)
    (h : ∀ i, m^2 ≤ c^2 * d i) (s : Finset n) :
    ((m^2)^(Fintype.card n - s.card) * (c^2)^s.card) * (∏ i ∈ s, d i) ≤
      ∏ i, c^2 * d i := by
  have hn (i : n) : 0 ≤ c^2 * d i := (sq_nonneg m).trans (h i)
  calc
    _ = (∏ _i ∈ sᶜ, m^2) * (∏ i ∈ s, c^2 * d i) := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const,Finset.card_compl,mul_assoc]
    _ ≤ (∏ i ∈ sᶜ, c^2 * d i) * (∏ i ∈ s, c^2 * d i) :=
      mul_le_mul_of_nonneg_right
        (Finset.prod_le_prod (fun _ _ => sq_nonneg _) (fun i _ => h i))
        (Finset.prod_nonneg fun i _ => hn i)
    _ = _ := Finset.prod_compl_mul_prod s (fun i => c^2 * d i)

/-- Keep the scale on the selected degree and the mass on the omitted degree. -/
theorem twisted_grade (X : Op n) (h0 : 0 ≤ X) (m c : ℝ)
    (hmin : m^2 • (1 : Op n) ≤ c^2 • X) (s : Finset n) :
    ((m^2)^(Fintype.card n - s.card) * (c^2)^s.card) * (quant X s s).re ≤
      ‖(c^2 • X).det‖ := by
  obtain ⟨U,d,rfl⟩ := spectral_exists X (IsSelfAdjoint.of_nonneg h0)
  have hd : ∀ i, m^2 ≤ c^2 * d i := by
    rw [← spectral_one U,spectral_smul,spectral_smul,spectral_le] at hmin
    intro i
    simpa only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] using hmin i
  have hu : (∑ t : Finset n, Complex.normSq (quant U.val s t)) = 1 := by
    simpa only [spectral_one,quant_one,Matrix.one_apply_eq,Complex.one_re,
      Pi.one_apply,Finset.prod_const_one,mul_one] using (quant_spectral_diag_re U 1 s).symm
  have hdet : (c^2 • spectral U d).det = ((∏ i, c^2 * d i : ℝ) : ℂ) := by
    rw [spectral_smul,spectral,twist_formula,Matrix.det_mul,Matrix.det_mul,mul_right_comm,
      ← Matrix.det_mul,show U.val * star U.val = 1 from U.property.2,
      Matrix.det_one,one_mul,Matrix.det_diagonal,Complex.ofReal_prod]
    rfl
  rw [hdet,quant_spectral_diag_re,Finset.mul_sum]
  calc
    _ ≤ ∑ t : Finset n, Complex.normSq (quant U.val s t) * (∏ i, c^2 * d i) := by
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases h : s.card = t.card
      · rw [mul_left_comm,h]
        exact mul_le_mul_of_nonneg_left (twisted_product d m c hd t) (Complex.normSq_nonneg _)
      · simp [quant_grade U.val s t h]
    _ = ∏ i, c^2 * d i := by rw [← Finset.sum_mul,hu,one_mul]
    _ ≤ _ := by rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _

end Grade

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    (z : ℂ) {m : ℝ} (hn : ‖z‖ = m) (hm : 0 < m) (hm1 : m ≤ 1) (hz : z ≠ 1)
include h hn hm hm1 hz

/-- The precise loss per omitted pair is |1-z| / m. -/
theorem twisted_minor_four (l : List (Component N)) :
    (m^2)^l.length * (‖1-z‖^(6*N.val^4) *
      ‖berezinOn (gaussianOn (onSpin chargeConj *
        (overlap cut U + twistedPhase N (z/(1-z)))) * word l) / massIntegral N‖)^4 ≤
      (‖1-z‖^2)^l.length * ‖gluinoIntegral cut U m 0‖^4 := by
  let c := ‖1-z‖
  let B := overlap cut U + twistedPhase N (z/(1-z))
  have hB : (onSpin chargeConj * B)ᵀ = -(onSpin chargeConj * B) :=
    twisted_shift_skew cut U h _
  have hg : c^2 • (star B * B) = star (massive cut U m) * massive cut U m :=
    twisted_shift_gram cut U h z hn hz
  have hmin : m^2 • (1 : FieldOp N) ≤ c^2 • (star B * B) := by
    rw [hg,massive_gram cut U h]
    exact le_add_of_nonneg_right
      (smul_nonneg (sub_nonneg.mpr (pow_le_one₀ hm.le hm1)) (star_mul_self_nonneg _))
  rw [norm_div,mass_integral_norm,div_one]
  change (m^2)^l.length * (c^(6*N.val^4) *
    ‖berezinOn (gaussianOn (onSpin chargeConj * B) * word l)‖)^4 ≤
      (c^2)^l.length * ‖gluinoIntegral cut U m 0‖^4
  rcases berezin_minor hB l with he | ⟨s,hs,he⟩
  · rw [he,mul_zero,zero_pow (by decide : (4:ℕ) ≠ 0),mul_zero]
    positivity
  have hminor := minor_diagonal (onSpin chargeConj * B) s
  rw [charge_gram,← he,← pow_mul] at hminor
  have hb := twisted_grade (star B * B) (star_mul_self_nonneg _) m c hmin s
  rw [hs,hg,massive_gram_det cut U h m] at hb
  have hcard : l.length + s.card = 12*N.val^4 := by
    rw [← hs,Nat.sub_add_cancel (Finset.card_le_univ s)]
    simp [Component,Lattice,Fintype.card_prod,ZMod.card]
    ring
  have hc : (c^(6*N.val^4))^4 = (c^2)^l.length * (c^2)^s.card := by
    rw [← pow_add,hcard,← pow_mul,← pow_mul,show 6*N.val^4*4 = 2*(12*N.val^4) by ring]
  calc
    _ = (c^2)^l.length * (((m^2)^l.length * (c^2)^s.card) *
        ‖berezinOn (gaussianOn (onSpin chargeConj * B) * word l)‖^4) := by
      rw [mul_pow,hc]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hminor (by positivity)).trans hb) (by positivity)

theorem twisted_minor_bound (l : List (Component N)) :
    ‖1-z‖^(6*N.val^4) *
      ‖berezinOn (gaussianOn (onSpin chargeConj *
        (overlap cut U + twistedPhase N (z/(1-z)))) * word l) / massIntegral N‖ ≤
      (Real.sqrt (m/2))⁻¹ ^ l.length * ‖gluinoIntegral cut U m 0‖ := by
  have hc : ‖1-z‖ ≤ (2:ℝ) := by
    refine (norm_sub_le (1:ℂ) z).trans ?_
    rw [norm_one,hn]
    linarith only [hm1]
  have h4 : (Real.sqrt (m/2))^4 = (m/2)^2 := by
    rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (by positivity)]
  have hmul : ((2:ℝ)^2)^l.length * ((m/2)^2)^l.length = (m^2)^l.length := by
    rw [← mul_pow,← mul_pow,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [inv_pow,le_inv_mul_iff₀ (by positivity : 0 < (Real.sqrt (m/2))^l.length)]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (norm_nonneg _)
  rw [mul_pow,← pow_mul,Nat.mul_comm l.length 4,pow_mul,h4]
  apply (mul_le_mul_iff_right₀ (show 0 < ((2:ℝ)^2)^l.length by positivity)).mp
  rw [← mul_assoc,hmul]
  exact (twisted_minor_four cut U h z hn hm hm1 hz l).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hc 2) _)
      (by positivity))

end
end Paper.Occupied
