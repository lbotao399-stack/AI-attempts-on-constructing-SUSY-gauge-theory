import LocalBounds.ScaleWords
import LocalBounds.BracketBounds

/-!
# Scaling compressed words and the two actual ray charges

The scale on each charge is the positive square root of the scale
on lengths. Both bracket identities are derived on the original
common domain, before taking limits.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4700

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
local notation "OpH" => H →L[ℂ] H
open UniformGradient Displace.Terms
variable {g : Generators m} {φ : Grading s} {z : Z}
    {W : ℕ → Ops D} {M Δ : ℝ} {N : ℕ}

theorem Compose.scale_cut (s : Sector D) (hr : 0 < r) (he : 0 < e)
    (Δ : ℝ) (W : ℕ → Ops D) (i : ℕ) :
    cutAt (unitSector s hr) e (scaleWord r Δ W i) = (↑(r^Δ):ℂ) • cutAt s (e/r) (W i) := by
  rw [scaleWord,map_smul,cutAt,cutAt,dif_pos he,dif_pos (div_pos he hr)]
  exact congrArg (fun U : OpH => (↑(r^Δ):ℂ) • U) (unit_compress s hr he.le (W i))

theorem Compose.scale_value (hr : 0 < r) (he : 0 < e)
    (Δ : ℝ) (h : wholeBounds s W M N) :
    wordValue (unitSector s hr) (scaleWord r Δ W) e = (↑(r^Δ):ℂ) • wordValue s W (e/r) := by
  obtain ⟨A,hA⟩ := cauchySeq_tendsto_of_complete (h.2 _ (div_pos he hr)).1
  rw [wordValue,wordValue,hA.limUnder_eq]
  exact ((hA.const_smul (↑(r^Δ):ℂ)).congr' (Eventually.of_forall
    fun i => (scale_cut s hr he Δ W i).symm)).limUnder_eq

omit [CompleteSpace H] in
theorem Compose.scale_bracket (hr : 0 < r) (Δ : ℝ) (Q : Ops D) (W : ℕ → Ops D) :
    scaleWord r (Δ+1/2) (wordBracket Q W) =
      wordBracket ((↑(Real.sqrt r):ℂ) • Q) (scaleWord r Δ W) := by
  funext i
  simp only [scaleWord,wordBracket,Real.rpow_add hr,Real.sqrt_eq_rpow,
    Complex.ofReal_mul,smul_sub,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]
  exact smul_sub ((↑(r^Δ):ℂ) * ↑(r^((1:ℝ)/2))) (Q * W i) (W i * Q)

theorem Compose.scale_bracket_bound (hr : 0 < r)
    (h : wholeBounds (unitSector s hr) (scaleWord r Δ W) M N) {Q : Ops D}
    (eq : ∀ e : ℝ, 0 < e → ∃ R : OpH, ‖R‖ ≤ 2 * Real.sqrt e ∧
      ∀ i, cutAt s e (wordBracket Q W i) = R * cutAt s e (W i) - cutAt s e (W i) * R) :
    wholeBounds (unitSector s hr) (scaleWord r (Δ+1/2) (wordBracket Q W)) (4*M) (N+1) := by
  rw [scale_bracket hr]
  apply bracket_bound h
  intro e he
  obtain ⟨R,hR,k⟩ := eq _ (div_pos he hr)
  refine ⟨(↑(Real.sqrt r):ℂ) • R,?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _)).trans_eq ?_
    rw [mul_left_comm,← Real.sqrt_mul hr.le,mul_div_cancel₀ _ hr.ne']
  intro i
  rw [← scale_bracket hr,scale_cut s hr he,scale_cut s hr he,k]
  simp only [Real.rpow_add hr,Real.sqrt_eq_rpow,Complex.ofReal_mul,smul_sub,
    smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

theorem Compose.scale_ray_bounds (q : Charges g φ) (hz : det z (perp z) = 1) (hr : 0 < r)
    (h : wholeBounds (unitSector s hr) (scaleWord r Δ W) M N) :
    wholeBounds (unitSector s hr) (scaleWord r (Δ+1/2) (wordBracket (rayOp q z) W)) (4*M) (N+1) ∧
    wholeBounds (unitSector s hr) (scaleWord r (Δ+1/2) (wordBracket (rayOp q z).dagger W)) (4*M) (N+1) := by
  let S := rayAlgebra q.physical hz
  constructor
  · exact scale_bracket_bound hr h fun e he => ⟨_,(S.op_norm q.cut he.le 0).1,
      fun i => (ray_brackets q hz he (W i)).1⟩
  · exact scale_bracket_bound hr h fun e he => ⟨_,(S.op_norm q.cut he.le 0).2,
      fun i => (ray_brackets q hz he (W i)).2⟩

#print axioms XuGap.Compose.scale_cut
#print axioms XuGap.Compose.scale_value
#print axioms XuGap.Compose.scale_bracket
#print axioms XuGap.Compose.scale_bracket_bound
#print axioms XuGap.Compose.scale_ray_bounds
end XuGap
