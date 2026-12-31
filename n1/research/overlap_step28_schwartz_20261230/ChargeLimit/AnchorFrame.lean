import ChargeLimit.OneFieldBatch

/-! A divergence vector, the upper transformation and the diagonal mixed Gram row control the three fitted coordinates up to phase. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

structure Frame (H : Type) where
  dS : H
  dT : H
  aS : H
  aT : H
  b : H
  rS : H
  rT : H

namespace Frame
variable (P : Frame H)

def div (x : Fit) := x 0 • P.dS + x 1 • P.dT
def act (x : Fit) := x 0 • P.aS + x 1 • P.aT
def right (x : Fit) := star (x 0) • P.rS + star (x 1) • P.rT
def changeAt (x : Fit) := P.act x - x 2 • P.b
def pair (x : Fit) : WithLp 2 (H × H) := WithLp.toLp 2 (P.act x,P.right x)
def energy (x : Fit) : ℝ := ‖P.pair x‖ ^ 2

lemma energy_eq (x : Fit) : P.energy x = ‖P.act x‖ ^ 2 + ‖P.right x‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

lemma scale (t : ℂ) (x : Fit) : ‖P.pair (t • x)‖ = ‖t‖ * ‖P.pair x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,← energy,← energy,P.energy_eq,P.energy_eq]
  simp only [act,right,Pi.smul_apply,smul_eq_mul,star_mul',mul_smul,← smul_add,norm_smul,norm_star]
  ring

structure Calibrated (u : Fit) : Prop where
  leading : u 0 ≠ 0
  energy_pos : 0 < P.energy u
  divergence : P.div u = 0
  varied : P.changeAt u = 0
  active : P.dT ≠ 0
  visible : P.b ≠ 0

variable {P}

theorem energised (hv : P.b ≠ 0) (hw : u 2 ≠ 0) (h : P.changeAt u = 0) :
    0 < P.energy u := by
  have ha : P.act u = u 2 • P.b := sub_eq_zero.mp h
  rw [energy_eq,ha]
  exact add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero hw hv))) (sq_nonneg _)

lemma Calibrated.norm_pos (h : P.Calibrated u) : 0 < ‖P.pair u‖ := by
  exact lt_of_le_of_ne (norm_nonneg _) fun he =>
    (ne_of_gt h.energy_pos) (by rw [energy,← he,zero_pow (by decide : 2 ≠ 0)])

def multiple (x u : Fit) : ℂ := x 0 / u 0
def miss (x u : Fit) (i : Fin 3) := x i - multiple x u * u i

lemma zero (h : P.Calibrated u) (x : Fit) : miss x u 0 = 0 := by
  rw [miss,multiple,div_mul_cancel₀ _ h.leading,sub_self]

lemma shift (a b : H) (x u : Fit) :
    (x 0 • a + x 1 • b) - multiple x u • (u 0 • a + u 1 • b) =
      miss x u 0 • a + miss x u 1 • b := by
  simp only [miss,smul_add,sub_smul,mul_smul]
  abel

lemma Calibrated.div_eq (h : P.Calibrated u) (x : Fit) :
    P.div x = miss x u 1 • P.dT := by
  have he : P.div x - multiple x u • P.div u = miss x u 0 • P.dS + miss x u 1 • P.dT :=
    shift _ _ x u
  simpa only [h.divergence,smul_zero,sub_zero,zero h x,zero_smul,zero_add] using he

lemma Calibrated.variation_eq (h : P.Calibrated u) (x : Fit) :
    P.changeAt x = miss x u 1 • P.aT - miss x u 2 • P.b := by
  have he : P.act x - multiple x u • P.act u = miss x u 0 • P.aS + miss x u 1 • P.aT :=
    shift _ _ x u
  rw [zero h x,zero_smul,zero_add,sub_eq_zero.mp h.varied] at he
  rw [changeAt,← he,miss,sub_smul,mul_smul]
  abel

end Frame

end ChargeLimit.Stability
