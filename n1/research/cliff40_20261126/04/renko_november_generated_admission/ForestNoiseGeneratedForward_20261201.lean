import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group

namespace ForestNoiseGeneratedForward

theorem rebuild_child {G : Type*} [Group G] (V gy P gx : G) :
    V⁻¹*(V*gy*P⁻¹*gx⁻¹)*gx*P=gy := by group

theorem normalized_center (A B c : ℝ) (hc : c ≠ 0) :
    (c*A)/(c*B)=A/B := by
  by_cases h : B=0
  · simp [h]
  · field_simp [hc,h]

theorem covariance_factor (c f h fh : ℝ) :
    c*fh-f*(c*h)=c*(fh-f*h) := by ring

theorem quotient_coefficient (N Z dN dZ k : ℝ) (hZ : Z ≠ 0)
    (h : dN = k*Z+N/Z*dZ) :
    (dN-(N/Z)*dZ)/Z=k := by
  rw [h]
  field_simp [hZ]
  ring

theorem adjoint_second :
    (4:ℚ)/3*(1/16-(1/4)*(1/8))=1/24 := by norm_num

theorem centered_minimax (m M a : ℝ) (hm : 0 < m)
    (hM : m ≤ M) (ha : 0 < a) :
    (M-m)/(M+m) ≤ max |M/a-1| |m/a-1| := by
  let d := max |M/a-1| |m/a-1|
  have hd : 0 ≤ d := (abs_nonneg _).trans (le_max_left ..)
  have hMpos : 0 < M := hm.trans_le hM
  have hs : 0 < M+m := by linarith
  change (M-m)/(M+m) ≤ d
  apply (div_le_iff₀ hs).2
  by_cases h : 1 ≤ d
  · have hh := mul_le_mul_of_nonneg_right h hs.le
    linarith
  have h1 : M/a-1 ≤ d := (le_abs_self _).trans (le_max_left ..)
  have h2 : 1-m/a ≤ d := by
    have hh := (neg_le_abs (m/a-1)).trans (le_max_right |M/a-1| |m/a-1|)
    linarith
  have hx : M ≤ a*(1+d) := by
    have hh := (div_le_iff₀ ha).1 (show M/a≤1+d by linarith)
    nlinarith
  have hy : a*(1-d) ≤ m := by
    have hh := (le_div_iff₀ ha).1 (show 1-d≤m/a by linarith)
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right hx (by linarith : 0≤1-d)
  have h4 := mul_le_mul_of_nonneg_right hy (by linarith : 0≤1+d)
  nlinarith

#print axioms rebuild_child
#print axioms normalized_center
#print axioms covariance_factor
#print axioms quotient_coefficient
#print axioms adjoint_second
#print axioms centered_minimax
end ForestNoiseGeneratedForward

