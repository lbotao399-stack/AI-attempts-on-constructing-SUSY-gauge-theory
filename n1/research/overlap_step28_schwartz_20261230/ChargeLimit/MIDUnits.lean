import ChargeLimit.MIDResponse

/-! Exact total mode length and a uniform Wilson lower bound. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.HardStep

open Screening (probe shape wilsonCost)
open Fluctuation (shift signedShift gaugeForm signedForm)
open Saddle.Matching (wilsonAt signedAt)
variable {i j : Fin 4} {β : ℝ} {N : ℕ+} {c : SU2 → ℝ} {A : Tree.Links N}
open Screening (cosSite sinSite mesh)
open ComplexLink (length_sq length_nonneg)

lemma norm_probe (i : Fin 4) (f : Screening.Sites N) :
    Forest.mass (probe i f) = ∑ x, (f x)^2 := by
  rw [Forest.mass,Finset.sum_eq_single 2]
  · rw [Whitney.edgeMass,Finset.sum_eq_single i]
    · simp [Whitney.mass,probe]
    · intro j _ hj
      simp [Whitney.mass,probe,hj]
    · simp
  · intro a _ ha
    simp [Whitney.edgeMass,Whitney.mass,probe,ha]
  · simp

lemma sum_sq (i j : Fin 4) (N : ℕ+) :
    Forest.mass (mode i j false N) + Forest.mass (mode i j true N) = (N.val:ℝ)^4 := by
  simp only [mode,shape,Bool.false_eq_true,if_false,if_true,norm_probe,← Finset.sum_add_distrib,
    Screening.squares,Finset.sum_const,Finset.card_univ,TreeHaar.card_sites,nsmul_eq_mul,
    Nat.cast_pow,mul_one]

lemma size (i j : Fin 4) (s : Bool) (N : ℕ+) :
    ComplexLink.length (mode i j s N) ≤ (N.val:ℝ)^2 := by
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [length_sq,← pow_mul,show (2:ℕ)*2=4 by rfl,← sum_sq i j N]
  simp only [← length_sq]
  cases s
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

lemma cost_lower (n : 4 ≤ N.val) : (N.val:ℝ)^2 ≤ wilsonCost N := by
  have hp : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (Screening.mesh_pos N))
  rw [Infrared.cost_scaled,mesh,div_pow,div_mul_cancel₀ _ (by positivity)]
  have hu := Real.pi_gt_three
  have hv : (2 * Real.pi)^2 ≤ Infrared.scale * (1/4) := by
    unfold Infrared.scale
    nlinarith [mul_nonneg (sq_nonneg Real.pi)
      (show 0 ≤ Real.pi^2 - 8 by nlinarith)]
  exact hv.trans (mul_le_mul_of_nonneg_left (Infrared.fraction_bounds n).1 Infrared.scale_pos.le)

end ChargeLimit.HardStep
