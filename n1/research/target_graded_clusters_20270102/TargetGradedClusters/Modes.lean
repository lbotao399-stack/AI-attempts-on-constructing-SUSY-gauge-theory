import TargetGradedClusters.Schwartz
import TorusReconstruction

/-! Lift the original compactly cut off periodic modes to complex Schwartz functions. All partial sums use one compact set. -/

namespace TargetGradedClusters
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint
abbrev Chart (d : ℕ) := Fin d → ℝ
abbrev Test (d : ℕ) := 𝓢(Chart d, ℂ)

def mode {d : ℕ} (a : Chart d) {δ : ℝ} (b : 0 < δ) (n : Fin d → ℤ) : Test d :=
  HasCompactSupport.toSchwartzMap (f := cutoffMode d a δ n)
    (HasCompactSupport.mul_right (f' := cubePhase d (-n)) (jointCutoff_compact a δ b))
    (contDiff_infty.mpr fun _ => cutoffMode_smooth a δ n)

theorem mode_apply {d : ℕ} (a : Chart d) {δ : ℝ} (b : 0 < δ) (n : Fin d → ℤ) (x : Chart d) :
    mode a b n x = cutoffMode d a δ n x := rfl

theorem partial_sum {d : ℕ} (a : Chart d) {δ : ℝ} (b : 0 < δ)
    (z : (Fin d → ℤ) → ℂ) (t : Finset (Fin d → ℤ)) :
    ⇑(∑ i ∈ t, z i • mode a b i) = fun x => ∑ i ∈ t, z i * cutoffMode d a δ i x := by
  funext x
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul,mode_apply]

theorem common_box {d : ℕ} (a : Chart d) {δ : ℝ} (b : 0 < δ)
    (f : Test d) (e : tsupport ⇑f ⊆ openCube d a)
    (z : (Fin d → ℤ) → ℂ) (t : Finset (Fin d → ℤ)) :
    tsupport ⇑((∑ i ∈ t, z i • mode a b i) - f) ⊆ closedCube d a := by
  refine closure_minimal ?_ (compact_closedCube a).isClosed
  intro x hx
  by_contra hn
  have h : f x = 0 := by
    by_contra ne
    have m := e (subset_closure (Function.mem_support.mpr ne))
    exact hn (fun i hi => Set.Ioo_subset_Icc_self (m i hi))
  apply hx
  change (∑ i ∈ t, z i • mode a b i) x - f x = 0
  rw [partial_sum a b z t]
  simp [cutoffMode,h,jointCutoff_zero_outside a δ b x hn]

end
end TargetGradedClusters

#print axioms TargetGradedClusters.Chart
#print axioms TargetGradedClusters.Test
#print axioms TargetGradedClusters.mode
#print axioms TargetGradedClusters.mode_apply
#print axioms TargetGradedClusters.partial_sum
#print axioms TargetGradedClusters.common_box
