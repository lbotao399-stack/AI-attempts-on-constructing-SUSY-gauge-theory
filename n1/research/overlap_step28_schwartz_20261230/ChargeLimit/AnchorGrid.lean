import ChargeLimit.AnchorQuadratic

/-! Ten rational substitutions determine the constant and all nine complex entries. The two cross samples recover both orientations, including for a non-Hermitian coefficient matrix. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Complex (I)
variable {c : ℂ} {K : Coeff} {δ : ℝ}

def Grid (F : Fit → ℂ) (δ : ℝ) :=
  ‖F 0‖ ≤ δ ∧ (∀ i, ‖F (e i)‖ ≤ δ) ∧ ∀ (i j : Fin 3), i < j →
    ‖F (e i + e j)‖ ≤ δ ∧ ‖F (e i + I • e j)‖ ≤ δ

lemma at_zero : quad c K 0 = c := by simp [quad,bil]
lemma at_one (i : Fin 3) : quad c K (e i) = c + K i i := by rw [quad,bil_e]

def cross (F : Fit → ℂ) (x y z : Fit) := F z - F x - F y + F 0

lemma plus (i j : Fin 3) :
    cross (quad c K) (e i) (e j) (e i + e j) = K i j + K j i := by
  rw [cross,at_zero,at_one,at_one,quad,(bil_add _ _ _ _).1,(bil_add _ _ _ _).2,
    (bil_add _ _ _ _).2]
  simp only [bil_e]
  ring

lemma imag (i j : Fin 3) :
    cross (quad c K) (e i) (e j) (e i + I • e j) = I * (K i j - K j i) := by
  rw [cross,at_zero,at_one,at_one,quad,(bil_add _ _ _ _).1,(bil_add _ _ _ _).2,
    (bil_add _ _ _ _).2]
  simp only [(bil_scale _ _ _ _).1,(bil_scale _ _ _ _).2,bil_e,Complex.star_def,Complex.conj_I]
  rw [← mul_assoc (-I) I,neg_mul I I,Complex.I_mul_I]
  ring

lemma cross_estimate {F : Fit → ℂ} {a b d : Fit} (h₀ : ‖F 0‖ ≤ δ) (ha : ‖F a‖ ≤ δ)
    (hb : ‖F b‖ ≤ δ) (hd : ‖F d‖ ≤ δ) : ‖cross F a b d‖ ≤ 4 * δ := by
  unfold cross
  refine (norm_add_le _ _).trans ?_
  linarith [norm_sub_le (F d) (F a),norm_sub_le (F d - F a) (F b)]

lemma upper (h : Grid (quad c K) δ) (i j : Fin 3) (hij : i < j) :
    ‖K i j‖ ≤ 4 * δ ∧ ‖K j i‖ ≤ 4 * δ := by
  have hp := cross_estimate h.1 (h.2.1 i) (h.2.1 j) (h.2.2 i j hij).1
  have hm := cross_estimate h.1 (h.2.1 i) (h.2.1 j) (h.2.2 i j hij).2
  rw [plus] at hp
  rw [imag,norm_mul,Complex.norm_I,one_mul] at hm
  have ha := norm_add_le (K i j + K j i) (K i j - K j i)
  have hb := norm_sub_le (K i j + K j i) (K i j - K j i)
  rw [show K i j + K j i + (K i j - K j i) = 2*K i j by ring,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at ha
  rw [show K i j + K j i - (K i j - K j i) = 2*K j i by ring,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at hb
  constructor <;> linarith

lemma coefficient (h : Grid (quad c K) δ) (i j : Fin 3) : ‖K i j‖ ≤ 4 * δ := by
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact (upper h i j hij).1
  · have h0 := h.1
    have h1 := h.2.1 i
    rw [at_zero] at h0
    rw [at_one] at h1
    have ht := norm_sub_le (c+K i i) c
    rw [add_sub_cancel_left] at ht
    linarith [norm_nonneg c]
  exact (upper h j i hji).2

end ChargeLimit.Stability
