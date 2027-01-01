import SourceWeights.Physical

/-! Apply the fixed signed coefficients without enlarging the derivative rate. Keep the subtraction sign and one factor of the coupling at every order. -/
namespace XuGap.ColumnWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open WindowJets (marked Prices RowsAt)
open WickJets (priced)
open LocalRows (tau tau_nn)
open SourceWeights (Estimates charge pullPrice pullRate transportRate faceSite bondSite)
open AxialCopies (Geometry Squares cell center root)
open PatchGap (Label Plaquette potential Data rows)
open PhysicalWindows (Coordinate parents keep held)
open Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P B₀ M l m : ℕ} [NeZero l] [NeZero m]
    {t D A B W ρ Z k α β γ : ℝ} {f g : E → ℝ}

variable {x : E} (ht : 0 ≤ t)

include ht in
theorem scalar {a : ℝ} (ha : ‖a‖ ≤ B) (p : marked N x t D A f) :
    marked N x t D (B*A) (fun v => a * f v) := by
  have e := (WindowJets.fixed a ha ht (le_refl 0)).mul p
  rwa [zero_add] at e

theorem subtract (p : priced N x D (t*A) f) (q : priced N x D (t*B) g) :
    priced N x D (t*(A+B)) (fun v => f v - g v) := by
  have u := WindowJets.scalar (-1) (show ‖(-1:ℝ)‖ ≤ 1 by simp) q
  simp only [one_mul,neg_mul] at u
  rw [mul_add]
  simp only [sub_eq_add_neg]
  exact KernelJets.sum_two p u

include ht in
theorem widen (p : priced N x D (t*A) f) (hd : 0 ≤ D) (dj : D ≤ W) (a : A ≤ B) :
    priced N x W (t*B) f :=
  KernelJets.relax p hd dj ((norm_nonneg _).trans (WindowJets.cost p))
    (mul_le_mul_of_nonneg_left a ht)

include ht in
theorem relax {z : ℝ} (p : marked N x t D (A*Real.exp z) f)
    (hd : 0 ≤ D) (dj : D ≤ W) (a : A ≤ B) :
    marked N x t W (B*Real.exp z) f :=
  p.expand ht hd dj (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le)

end
end XuGap.ColumnWeights
#print axioms XuGap.ColumnWeights.scalar
#print axioms XuGap.ColumnWeights.subtract
#print axioms XuGap.ColumnWeights.widen
#print axioms XuGap.ColumnWeights.relax
