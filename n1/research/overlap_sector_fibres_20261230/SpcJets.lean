import GoT.Defs

/-! Weighted derivatives restricted to compact balls. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff SchwartzMap
open GoT
namespace SectorSeparable

theorem jet_space (n : ℕ) : SecondCountableTopology (E4 [×n]→L[ℝ] ℂ) := by
  induction n with
  | zero => exact (continuousMultilinearCurryFin0 ℝ E4 ℂ).toHomeomorph.secondCountableTopology
  | succ n ih =>
    letI := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E4) ℂ).toHomeomorph.secondCountableTopology

def jet (r k n : ℕ) (f : Test) :
    C(↥(Metric.closedBall (0 : E4) (r : ℝ)), E4 [×n]→L[ℝ] ℂ) where
  toFun x := ‖x.val‖ ^ k • iteratedFDeriv ℝ n f x.val
  continuous_toFun :=
    (continuous_subtype_val.norm.pow k).smul
      ((ContDiff.continuous_iteratedFDeriv (m := n) le_rfl (f.smooth n)).comp continuous_subtype_val)

theorem jet_sub (r k n : ℕ) (f g : Test) :
    jet r k n (f-g) = jet r k n f - jet r k n g := by
  ext x : 1
  change ‖x.val‖ ^ k • iteratedFDeriv ℝ n (⇑(f-g)) x.val =
    ‖x.val‖ ^ k • iteratedFDeriv ℝ n f x.val - ‖x.val‖ ^ k • iteratedFDeriv ℝ n g x.val
  rw [sub_eq_add_neg]
  change ‖x.val‖ ^ k • iteratedFDeriv ℝ n (⇑f + -⇑g) x.val = _
  rw [iteratedFDeriv_add_apply (g := -⇑g) (f.smooth _).contDiffAt (g.smooth _).neg.contDiffAt,
    iteratedFDeriv_neg_apply, smul_add, smul_neg, sub_eq_add_neg]

theorem jet_norm (r k n : ℕ) (f : Test) (x : ↥(Metric.closedBall (0 : E4) (r : ℝ))) :
    ‖jet r k n f x‖ = ‖x.val‖ ^ k * ‖iteratedFDeriv ℝ n f x.val‖ := by
  change ‖‖x.val‖ ^ k • iteratedFDeriv ℝ n f x.val‖ = _
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖x.val‖ ^ k)]

#print axioms SectorSeparable.jet_space
#print axioms SectorSeparable.jet
#print axioms SectorSeparable.jet_sub
#print axioms SectorSeparable.jet_norm
end SectorSeparable
