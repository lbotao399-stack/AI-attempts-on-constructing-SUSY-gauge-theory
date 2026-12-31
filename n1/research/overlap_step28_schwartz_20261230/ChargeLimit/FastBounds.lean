import ChargeLimit.CubeStrong

/-! A finite collection of derivative bounds for the higher order
quadrature argument. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

variable {d j m : ℕ} {K R : ℝ} {f : 𝓢(Points k,ℂ)} {u : Points k}

def Controls (d m : ℕ) (f : 𝓢(Points k,ℂ)) (K : ℝ) : Prop :=
  ∀ n ≤ m, ∀ x, (1 + ‖x‖)^d * ‖iteratedFDeriv ℝ n f x‖ ≤ K

lemma Controls.value (h : Controls d m f K) (x : Points k) :
    (1+‖x‖)^d * ‖f x‖ ≤ K := by simpa using h 0 (Nat.zero_le _) x

lemma Controls.nonneg (h : Controls d m f K) : 0 ≤ K :=
  le_trans (by positivity) (h.value 0)

lemma bounded_controls {S : Set 𝓢(Points k,ℂ)} (hS : Bornology.IsVonNBounded ℂ S)
    (d m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ f ∈ S, Controls d m f K := by
  obtain ⟨r,hr,hp⟩ := (schwartz_withSeminorms ℂ (Points k) ℂ
    |>.isVonNBounded_iff_finset_seminorm_bounded.mp hS) (Finset.Iic (d,m))
  refine ⟨(2:ℝ)^d*r,by positivity,fun f hf n hn x => ?_⟩
  refine (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(d,m))
    (k:=d) (n:=n) le_rfl hn f x).trans ?_
  exact mul_le_mul_of_nonneg_left (hp f hf).le (by positivity)

lemma shift_weight {x z : Points k} (hR : 0 ≤ R) (h : dist x z ≤ R) (d : ℕ) :
    (1+‖x‖)^d ≤ (1+R)^d * (1+‖z‖)^d := by
  rw [← mul_pow]
  have hz := dist_triangle x z 0
  rw [dist_zero_right,dist_zero_right] at hz
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg hR (norm_nonneg z)]) _

lemma Controls.local_bound (h : Controls d m f K) {x z : Points k}
    (hR : 0 ≤ R) (he : dist x z ≤ R) :
    (1+‖x‖)^d * ‖f z‖ ≤ (1+R)^d * K := by
  refine (mul_le_mul_of_nonneg_right (shift_weight hR he d) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.value z) (by positivity)

end ChargeLimit.Cubes
