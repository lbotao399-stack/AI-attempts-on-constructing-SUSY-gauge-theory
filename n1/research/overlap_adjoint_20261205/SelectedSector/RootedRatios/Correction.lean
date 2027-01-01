import RootedRatios.Enlargement

/-! The anchored correction relative to the original signed vacuum, uniformly also with prior excluded sites. -/
namespace XuGap.RootedRatios
noncomputable section
open scoped BigOperators

open ActualNativeFaceSelectorBall851 (Site)
open IndependentRatios (Vacuum Inserted Separated)
open RatioGas (attached pointed volume)
open scoped Classical
variable {I : Type} {m : ℕ} [NeZero m] (A : I → Finset (Site m))
    (D S : Finset (Site m)) (z : Site m)
    (b : Finset I → ℂ) {r : ℕ} {R : ℝ}
    (h : Vacuum A r 1 R b)
variable (p : I → ℝ) (q : RatioGas.Control A r p 1 R)
    (f : Finset I → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (estimate : ∀ v, ‖f v‖ ≤ C * ∏ i ∈ v, p i)
variable (ins : Inserted A r 1 R b S f C)

include h q estimate ins in
theorem nonempty :
    ‖total A D f - f ∅ * total A (D ∪ S) b‖ ≤
      C * Real.exp (2*R*S.card) * ‖total A D b‖ * (Real.exp (R*S.card)-1) := by
  have u := extra_sum A S p q
  have v := rest_sum A S D f b h.read ins.product ins.sum h.sum
  refine compare v (u.1.mul_left _) (row_bound A D S b h p q f ins.nonneg estimate) ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left u.2
    (mul_nonneg (mul_nonneg ins.nonneg (Real.exp_nonneg _)) (norm_nonneg _))

include h q estimate ins in
theorem correction :
    ‖total A D f - f ∅ * total A D b‖ ≤
      C * (Real.exp (3*R*S.card)-1) * ‖total A D b‖ := by
  have a : ‖f ∅‖ ≤ C := by simpa using estimate ∅
  have d := ((stable A D b h).2 S).2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f ∅ * total A (D ∪ S) b) _).trans ?_
  rw [← mul_sub,norm_mul,norm_sub_rev (total A (D ∪ S) b)]
  have v := mul_le_mul a d (norm_nonneg _) ins.nonneg
  refine (add_le_add (nonempty A D S b h p q f estimate ins) v).trans_eq ?_
  rw [show 3*R*(S.card:ℝ) = 2*R*S.card + R*S.card by ring,Real.exp_add]
  ring

include h q estimate ins in
theorem relative :
    ‖total A D f / total A D b - f ∅‖ ≤ C * (Real.exp (3*R*S.card)-1) ∧
    ‖total A D f / total A D b‖ ≤ C * Real.exp (3*R*S.card) := by
  have k := (stable A D b h).1
  have e : ‖total A D f / total A D b - f ∅‖ ≤ C * (Real.exp (3*R*S.card)-1) := by
    rw [div_sub' k,mul_comm (total A D b) (f ∅),norm_div,div_le_iff₀ (norm_pos_iff.mpr k)]
    exact correction A D S b h p q f estimate ins
  have a : ‖f ∅‖ ≤ C := by simpa using estimate ∅
  exact ⟨e,by linarith only [(norm_sub_norm_le _ _).trans e,a]⟩

end
end XuGap.RootedRatios
#print axioms XuGap.RootedRatios.nonempty
#print axioms XuGap.RootedRatios.correction
#print axioms XuGap.RootedRatios.relative
