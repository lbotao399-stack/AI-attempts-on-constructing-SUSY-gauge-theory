import XuGap.Sprint78FullResponse
import XuGap.Sprint78OppositeWitness

/-!
# Error bars for the effective response, in original units
-/
noncomputable section
namespace XuGap.Sprint78
open scoped InnerProductSpace ComplexConjugate
open Submodule Module XuGap.Sprint26 XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n K : ℕ} {U : Config n} {B ε t : ℝ}

variable [NeZero n]

theorem projected_dirac (d : Band U B) (w : Fields n) :
    let F := occupied d.F
    let L := receiver (physicalPlus n) F (trialMinus n)
    pr L (bandDirac d.F w) = pr L (pr F w) := by
  intro F L
  have h : L ≤ physicalPlus n := inf_le_right
  have act := band_binding (physicalPlus n) (occupied d.F) (onFields d.F)
    (bandDirac d.F) (band_graph d).1 (band_action d.F)
  rw [act, overlap_apply, map_add, pr_nested h, pr_zero.mpr (orthogonal_le h (pr_mem _ _)), add_zero]

theorem effective_error (s : Selection) (g : ready s B n K) (d : Band U B)
    (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) {δ : ℝ}
    (err : (n:ℝ)*‖bandDirac d.F (initial n 1) - signal n s.ε • sample n (neutralResponse 1)‖ ≤ δ) :
    let t := (1+s.D*s.C)*s.ε
    |effective d.F - Real.sqrt 2 / 2 * s.ε * ‖reader n 1‖| ≤ δ + 6*t*s.ε*‖reader n 1‖ := by
  let L := receiver (physicalPlus n) (occupied d.F) (trialMinus n)
  let A := trialPlus n
  let X := signal n s.ε • sample n (neutralResponse 1)
  let Y := bandDirac d.F (initial n 1)
  let t := (1+s.D*s.C)*s.ε
  have hx : (n:ℝ)*‖X‖ = s.ε * ‖reader n 1‖ := by
    unfold X
    rw [norm_smul, ← mul_assoc, exact_signal _ s.shift.1, (response_projection n).2]
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    linarith only [congrArg (fun u => u * s.ε * ‖reader n 1‖) h]
  have ha : (n:ℝ) * ‖pr A X‖ = Real.sqrt 2 / 2 * s.ε * ‖reader n 1‖ := by
    unfold X A
    rw [map_smul, (response_projection n).1, norm_smul, ← mul_assoc, exact_signal _ s.shift.1]
    ring
  have hL : (n:ℝ)*‖pr L Y‖ = effective d.F := by
    unfold Y L
    rw [projected_dirac, effective]
  have u := (abs_norm_sub_norm_le (pr L Y) (pr A X)).trans
    (norm_sub_le_norm_sub_add_norm_sub _ (pr L X) _)
  rw [← map_sub, norm_sub_rev (pr L X)] at u
  have a := u.trans (add_le_add (pr_contract L (Y-X)) (receiver_chord s g d q X))
  change (n:ℝ)*‖Y-X‖ ≤ δ at err
  change |effective d.F - _| ≤ δ + 6*t*s.ε*‖reader n 1‖
  rw [← hL, ← ha, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  have b := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n)
  change _ ≤ (n:ℝ)*(‖Y-X‖ + 6*t*‖X‖) at b
  linarith only [b,err, congrArg (fun k => 6*t*k) hx]

end XuGap.Sprint78
end

#print axioms XuGap.Sprint78.projected_dirac
#print axioms XuGap.Sprint78.effective_error
