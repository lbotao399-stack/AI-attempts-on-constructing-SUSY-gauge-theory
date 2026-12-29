import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CommonSea
set_option maxHeartbeats 1000000


/-! In field order, K is the cubic and R is the linear response.
    No relation between different coordinates of a row is needed. -/

def gluino (c m e χ : ℂ) := c*((1-m)*e+m*χ)

def gauge (c G K R : ℂ) := c*G+c^5*K+c^3*R

def kineticIncrement (c m e χ : ℂ) := c*m*(χ-e)

def responseIncrement (c m K R : ℂ) := c*m*((2-m)*K+R)

theorem kinetic_variation (c m e χ : ℂ) :
    gluino c m e χ - c*e = kineticIncrement c m e χ := by
  unfold gluino kineticIncrement
  ring

theorem gauge_variation {c m : ℂ} (hc : c^2 = 1-m) (G K R : ℂ) :
    c*(G+K+R)-gauge c G K R = responseIncrement c m K R := by
  have h : m = 1-c^2 := by rw [hc]; ring
  rw [h]
  unfold gauge responseIncrement
  ring

theorem complete_six {c m e χ G K R O b₁ b₂ b₃ b₄ b₅ b₆ : ℂ} (hc : c^2 = 1-m)
    (sum : b₁+b₂+b₃+b₄+b₅+b₆ = e-(G+K+R)-O) :
    c*b₁+c*b₂+c*b₃+c*b₄+(c*b₅+kineticIncrement c m e χ)+
      (c*b₆+responseIncrement c m K R) = gluino c m e χ - gauge c G K R - c*O := by
  rw [← kinetic_variation, ← gauge_variation hc G]
  calc
    _ = c*(b₁+b₂+b₃+b₄+b₅+b₆) + (gluino c m e χ - c*e) +
        (c*(G+K+R)-gauge c G K R) := by ring
    _ = _ := by rw [sum]; ring

theorem signed_kinetic_change (D c d : ℂ) :
    1-c*(1-D)*d-D = (1-c*d)*(1-D) := by ring

theorem kernel_jet (D δ c d : ℂ) :
    (1-c*(1-(D+δ))*d)-(1-c*(1-D)*d) = c*δ*d := by ring

theorem response_norm {c m K R : ℂ} (hc : ‖c‖ ≤ 1) (hm : ‖m‖ ≤ 1) :
    ‖responseIncrement c m K R‖ ≤ ‖m‖*(3*‖K‖ + ‖R‖) := by
  have a : ‖(2 : ℂ)-m‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [Complex.norm_ofNat]; linarith)
  have b : ‖c*m‖ ≤ ‖m‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  have d : ‖(2-m)*K+R‖ ≤ 3*‖K‖+‖R‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right a (norm_nonneg K)) le_rfl
  unfold responseIncrement
  rw [norm_mul]
  exact mul_le_mul b d (norm_nonneg _) (norm_nonneg _)

theorem kinetic_norm {c m e χ : ℂ} (hc : ‖c‖ ≤ 1) :
    ‖kineticIncrement c m e χ‖ ≤ ‖m‖*(‖χ‖+‖e‖) := by
  have b : ‖c*m‖ ≤ ‖m‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  unfold kineticIncrement
  rw [norm_mul]
  exact mul_le_mul b (norm_sub_le _ _) (norm_nonneg _) (norm_nonneg _)

#print axioms Overlap.CommonSea.gluino
#print axioms Overlap.CommonSea.gauge
#print axioms Overlap.CommonSea.kineticIncrement
#print axioms Overlap.CommonSea.responseIncrement
#print axioms Overlap.CommonSea.kinetic_variation
#print axioms Overlap.CommonSea.gauge_variation
#print axioms Overlap.CommonSea.complete_six
#print axioms Overlap.CommonSea.signed_kinetic_change
#print axioms Overlap.CommonSea.kernel_jet
#print axioms Overlap.CommonSea.response_norm
#print axioms Overlap.CommonSea.kinetic_norm

end Overlap.CommonSea
