import SingleGrowth
import LocalBounds.ParentWeight
import LocalBounds.LinearGrowth

/-!
# Both inner variations at fixed physical separation

Restore the original energy labels to identify the two limits.
For a uniform estimate keep the factor √r inside the bracket.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose UniformGradient
variable {g : Generators m} {φ : Grading s} {z : Z} {v : ℂ} {I : Finset UniformGradient.Chart}
    {ρ u M R : ℝ} {d : ℕ} {W : ℕ → Ops D}

theorem original_bounds (hr : 1 ≤ r) (h : wholeBounds (sector s (zero_lt_one.trans_le hr)) W M d) :
    wholeBounds s W (M*r^d) d := by
  have hr' := zero_lt_one.trans_le hr
  have hm := h.1
  refine ⟨by positivity,fun e he => ?_⟩
  have a := h.2 (r*e) (mul_pos hr' he)
  simp only [cut_units s hr' (mul_pos hr' he),mul_div_cancel_left₀ _ hr'.ne'] at a
  refine ⟨a.1,fun j => (a.2 j).trans ?_⟩
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hm
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

omit [CompleteSpace H] in
theorem scale_comm (B : Ops D) (W : ℕ → Ops D) (a : ℂ) :
    wordBracket (a • B) W = fun i => a • wordBracket B W i := by
  funext i
  simp only [wordBracket,smul_mul_assoc,mul_smul_comm]
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact (smul_sub a (B.act ((W i).act x)) ((W i).act (B.act x))).symm

theorem scale_bound (hr : 0 < r) (h : wholeBounds (sector s hr) W M d)
    (Q : Ops D) (hb : ∀ e, 0 < e → ∃ B : OpH, ‖B‖ ≤ 2 * √e ∧
      ∀ i, cutAt s e (wordBracket Q W i) = B * cutAt s e (W i) - cutAt s e (W i) * B) :
    wholeBounds (sector s hr) (fun i => (↑(√r):ℂ) • wordBracket Q W i) (4*M) (d+1) := by
  rw [← scale_comm]
  apply bracket_bound h
  intro e he
  obtain ⟨B,hn,hB⟩ := hb (e/r) (div_pos he hr)
  refine ⟨(↑(√r):ℂ) • B,?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg r)]
    apply (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)).trans_eq
    rw [mul_left_comm,← Real.sqrt_mul hr.le,mul_div_cancel₀ _ hr.ne']
  · intro i
    rw [cut_units s hr he,cut_units s hr he,scale_comm,map_smul,hB,
      smul_sub,smul_mul_assoc,mul_smul_comm]

theorem scaled_brackets (q : Charges g φ) (hz : det z (perp z) = 1) (hr : 0 < r)
    (h : wholeBounds (sector s hr) W M d) :
    wholeBounds (sector s hr) (fun i => (↑(√r):ℂ) • wordBracket (rayOp q z) W i)
      (4*M) (d+1) ∧
    wholeBounds (sector s hr) (fun i => (↑(√r):ℂ) • wordBracket (rayOp q z).dagger W i)
      (4*M) (d+1) := by
  let S := rayAlgebra q.physical hz
  constructor
  · exact scale_bound hr h _ fun e he => ⟨_,(S.op_norm q.cut he.le 0).1,
      fun i => (ray_brackets q hz he (W i)).1⟩
  · exact scale_bound hr h _ fun e he => ⟨_,(S.op_norm q.cut he.le 0).2,
      fun i => (ray_brackets q hz he (W i)).2⟩

omit [CompleteSpace H] in
theorem bracket_weight (T : SL2 → H ≃ₗᵢ[ℂ] H)
    {n : Spatial} {j k : ℝ} (Q : Ops D)
    (hq : actionWeight (fun a b => T (Compose.spinBoost a b)) n k Q.act)
    (hd : actionWeight (fun a b => T (Compose.spinBoost a b)) n k Q.dagger.act)
    (wt : wordBoost T n j W) :
    wordBoost T n (j+k) (wordBracket Q W) := by
  intro e he u v x y hx hy
  have a := wt e he (Q.dagger.act u) v (packetWeight k e • Q.dagger.act x) y
    (hd e he u x hx) hy
  have b := wt e he u (Q.act v) x (packetWeight k e • Q.act y)
    hx (hq e he v y hy)
  have h := a.sub b
  rw [sub_zero] at h
  refine h.congr fun i => ?_
  have pair := Q.dagger.pair
  rw [Ops.involution] at pair
  change _ = ⟪u,Q.act ((W i).act v) - (W i).act (Q.act v)⟫_ℂ -
    packetWeight (j+k) e * ⟪x,Q.act ((W i).act y) - (W i).act (Q.act y)⟫_ℂ
  rw [inner_smul_left,map_smul,inner_smul_right,inner_sub_right,inner_sub_right,
    ← pair,← pair,packet_add,weight_conjugate]
  ring

#print axioms XuGap.EnergyUnits.original_bounds
#print axioms XuGap.EnergyUnits.scale_comm
#print axioms XuGap.EnergyUnits.scale_bound
#print axioms XuGap.EnergyUnits.scaled_brackets
#print axioms XuGap.EnergyUnits.bracket_weight
end EnergyUnits
end XuGap
