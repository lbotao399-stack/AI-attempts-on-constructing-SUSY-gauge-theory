import ChargeLimit.FastSlope
import ChargeLimit.FastShift

/-! A tail parameter usable both for arbitrary Schwartz functions and
for functions supported in a fixed compact set. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

variable {d j m : ℕ} {K R : ℝ} {f : 𝓢(Points k,ℂ)} {u : Points k}

variable {T : ℝ}

def Tail (N : ℕ+) (a : ℝ) (j : ℕ) (f : 𝓢(Points k,ℂ)) (R T : ℝ) : Prop :=
  ∀ x z : Points k, ‖z‖ ≤ R → (N:ℝ)*a ≤ 2*(‖x‖+a) → x+z ∈ tsupport f →
    (2 / ((N:ℝ)*a))^j ≤ T

lemma slope_support (f : 𝓢(Points k,ℂ)) (v : Points k) :
    tsupport (slope f v) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  exact fun x hx => show x ∈ tsupport f from by
    by_contra hh
    exact hx (by rw [slope_apply,fderiv_of_notMem_tsupport ℝ hh]; rfl)

lemma Tail.slope (h : Tail N a j f R T) (v : Points k) :
    Tail N a j (Cubes.slope f v) R T :=
  fun x z hz he hx => h x z hz he (slope_support f v hx)

lemma Tail.mono (h : Tail N a j f R T) {r : ℝ} (hr : r ≤ R) :
    Tail N a j f r T := fun x z hz => h x z (hz.trans hr)

lemma no_tail {L : ℝ} (hf : ∀ x ∈ tsupport f, ‖x‖ ≤ L)
    (h : 2*(L+R+a) < (N:ℝ)*a) : Tail N a j f R 0 := by
  intro x z hz he hx
  have hb : ‖x‖ ≤ ‖x+z‖ + ‖z‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (x+z) z
  linarith [hf _ hx]

lemma shifted_distance (x u : Points k) : dist x (x+u) = ‖u‖ := by
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left]

lemma tail_point (ha : 0 < a) (ha' : a ≤ 1) (hu : ‖u‖ ≤ R)
    (hK : Controls (d+j) m f K) (hT : 0 ≤ T) (ht : Tail N a j f R T)
    (x : Points k) (he : (N:ℝ)*a ≤ 2*(‖x‖+a)) :
    (1+‖x‖)^d * ‖f (x+u)‖ ≤ T * ((1+R)^(d+j) * K) := by
  have hR := (norm_nonneg u).trans hu
  have hk := hK.nonneg
  by_cases hx : f (x+u) = 0
  · rw [hx,norm_zero,mul_zero]
    positivity
  have hb := hK.local_bound hR ((shifted_distance x u).le.trans hu)
  rw [pow_add,mul_comm ((1+‖x‖)^d),mul_assoc] at hb
  have e : 1 ≤ (2 / ((N:ℝ)*a)) * (1+‖x‖) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  refine (le_mul_of_one_le_left (by positivity) (one_le_pow₀ e (n:=j))).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul (ht x u hu he (subset_tsupport _ hx)) hb (by positivity) hT

end ChargeLimit.Cubes
