import PatchGap.Size

/-! Take normalized nonnegative averages before using the maximum norm. The length ceiling pays for repeated visits. The number of frame partners and orders gives no extra factor. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

variable {D H δ : ℝ} {N : ℕ}

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {I : Type} [Fintype I]

theorem avg_bound [NormedSpace ℝ E] {w : I → ℝ} (nn : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) {f : I → E} (d : ∀ i, ‖f i‖ ≤ D) : ‖∑ i, w i • f i‖ ≤ D := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i => w i * D) ?_).trans_eq ?_)
  · intro i _
    rw [norm_smul,Real.norm_of_nonneg (nn i)]
    exact mul_le_mul_of_nonneg_left (d i) (nn i)
  rw [← Finset.sum_mul,total,one_mul]

theorem Size.avg [NormedSpace ℝ E] {w : I → ℝ} (nn : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) {x d v : I → E} (h : ∀ i, Size H D (x i) (d i) (v i)) :
    Size H D (∑ i, w i • x i) (∑ i, w i • d i) (∑ i, w i • v i) := by
  refine ⟨avg_bound nn total (fun i => (h i).base),avg_bound nn total (fun i => (h i).speed),?_⟩
  rw [← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  exact avg_bound nn total (fun i => (h i).error)

theorem Size.prod {x d v : E} {y e u : F} (h : Size H D x d v) (k : Size H D y e u) :
    Size H D (x,y) (d,e) (v,u) := by
  constructor
  · exact max_le h.base k.base
  · exact max_le h.speed k.speed
  exact max_le h.error k.error

theorem Size.pi (hh : 0 ≤ H) (hd : 0 ≤ D) {x d v : I → E} (h : ∀ i, Size H D (x i) (d i) (v i)) :
    Size H D x d v :=
  ⟨(pi_norm_le_iff_of_nonneg hd).mpr fun i => (h i).base,
    (pi_norm_le_iff_of_nonneg hh).mpr fun i => (h i).speed,
    (pi_norm_le_iff_of_nonneg hd).mpr fun i => (h i).error⟩

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.avg_bound
#print axioms XuGap.PatchGap.Size.avg
#print axioms XuGap.PatchGap.Size.prod
#print axioms XuGap.PatchGap.Size.pi
