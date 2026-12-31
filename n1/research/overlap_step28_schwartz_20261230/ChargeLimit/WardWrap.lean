import ChargeLimit.WardAppend

/-! On the part seen by a compact probe the arbitrary choice
of representatives cannot introduce a jump at the periodic cut. -/
noncomputable section
open Paper Filter Set Metric
open scoped SchwartzMap Topology
namespace ChargeLimit.LatticeWard
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ} {f : 𝓢(Points k,ℂ)} {L : Regulators}

lemma interior (ha : 0 < a) {x : ZMod N.val} {m : ℤ} (he : x = m)
    (h : 2 * |a * (m:ℝ)| < (N:ℝ)*a) : x.valMinAbs = m := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (show |a * (m:ℝ)| < (N:ℝ)*a/2 by linarith)
  rw [ZMod.valMinAbs_spec]
  refine ⟨he,?_,?_⟩
  · have hm : -(N:ℝ) < (m:ℝ)*2 := by
      apply lt_of_mul_lt_mul_right _ ha.le
      linarith
    exact_mod_cast hm
  have hm : (m:ℝ)*2 ≤ (N:ℝ) := by
    apply le_of_mul_le_mul_right _ ha
    linarith
  exact_mod_cast hm

lemma local_step (ha : 0 < a) {R : ℝ} (hr : 2*(R+a) < (N:ℝ)*a)
    (x : ZMod N.val) (hx : |a * ((x+1).valMinAbs:ℝ)| ≤ R ∨
      |a * (x.valMinAbs:ℝ) + a| ≤ R) :
    (x+1).valMinAbs = x.valMinAbs + 1 := by
  rcases hx with hx | hx
  · have he : x = (((x+1).valMinAbs - 1 : ℤ) : ZMod N.val) := by
      rw [Int.cast_sub,Int.cast_one,ZMod.coe_valMinAbs,add_sub_cancel_right]
    have ht : 2 * |a * (((x+1).valMinAbs - 1 : ℤ) : ℝ)| < (N:ℝ)*a := by
      rw [Int.cast_sub,Int.cast_one,mul_sub,mul_one]
      have hb := abs_sub (a * ((x+1).valMinAbs:ℝ)) a
      rw [abs_of_pos ha] at hb
      linarith
    have hv := interior (N:=N) ha he ht
    omega
  apply interior (N:=N) ha
  · rw [Int.cast_add,Int.cast_one,ZMod.coe_valMinAbs]
  rw [Int.cast_add,Int.cast_one,mul_add,mul_one]
  linarith

end ChargeLimit.LatticeWard
