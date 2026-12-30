import Mathlib

/-! Explicit normalization of the uncentered pressure and its uniform coefficient. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {a b ρ κ u K E H F t : ℝ}

def suppression (b ρ κ : ℝ) := (b*ρ/κ)^2

def price (t κ F : ℝ) := 32*F/(t^2*κ^2)

theorem suppression_mass (ha : 0 < a) (hk : 0 < κ) (b ρ : ℝ) :
    (a*ρ/(a*κ/b))^2 = suppression b ρ κ := by
  unfold suppression
  field_simp
  ring

theorem suppression_nonneg (b ρ κ : ℝ) : 0 ≤ suppression b ρ κ := sq_nonneg _

theorem pressure_price (ha : 0 < a) (hr : 0 < ρ) (hk : 0 < κ)
    (ht : 0 < t) (he : E ≤ suppression b ρ κ * F)
    (hm : t^2 * H ≤ 64*(suppression b ρ κ * K + E)) :
    a^2*H / (2*(a*ρ)^2) ≤ price t κ (K+F) * b^2 := by
  apply (div_le_iff₀ (by positivity : 0 < 2*(a*ρ)^2)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < t^2)
  calc
    _ = a^2 * (t^2 * H) := by ring
    _ ≤ a^2 * (64*(suppression b ρ κ * K + suppression b ρ κ * F)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm,he]) (sq_nonneg _)
    _ = _ := by unfold suppression price; field_simp; ring

theorem small_box (hu : 0 ≤ u) (hk : 0 ≤ K) (he : 0 ≤ E) (hc : E ≤ u*F)
    (hv : u*(K+F) ≤ 1/8) : 0 ≤ 4*u*K+4*E ∧ 4*u*K+4*E ≤ 1/2 := by
  exact ⟨by positivity, by linarith only [hc,hv]⟩

theorem weighted_price (ha : 0 < a) (hr : 0 < ρ) (hk : 0 < κ)
    (ht : 0 < t) (he : E ≤ suppression b ρ κ * F)
    (hm : t^2 * H ≤ 256*(suppression b ρ κ * K + E)) :
    a^2*H / (2*(a*ρ)^2) ≤ 4*price t κ (K+F) * b^2 := by
  have h := pressure_price (H := H/4) (K := K) ha hr hk ht he (by linarith only [hm])
  convert mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4) using 1 <;> ring

#print axioms XuGap.LocalIndex.suppression
#print axioms XuGap.LocalIndex.price
#print axioms XuGap.LocalIndex.suppression_mass
#print axioms XuGap.LocalIndex.suppression_nonneg
#print axioms XuGap.LocalIndex.pressure_price
#print axioms XuGap.LocalIndex.small_box
#print axioms XuGap.LocalIndex.weighted_price

end XuGap.LocalIndex
end
