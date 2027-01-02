import TargetLocalWard.Conjugation
import TargetLocalWard.Quarter

/-! The three on-axis Hessians agree as bilinear maps of link profiles. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+} {ρ σ : Chart N}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {P : Set (Edge N)} {f : GaugeField N → Y}
theorem exchange (h : PatchLaw ρ P f) (hd : ContDiffAt ℝ 2 (readField ρ f) 0)
    (a b c : Fin 3) (hop : (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0))
    (u v : Line N) :
    hess (readField ρ f) (axis a u) (axis a v) = hess (readField ρ f) (axis b u) (axis b v) := by
  have ht : Tendsto (fun w => (axis a w,axis b w)) (𝓝 (0 : Line N)) (𝓝 0) := by
    change Tendsto _ _ (𝓝 ((0,0) : Frame N × Frame N))
    simpa using ((axis a).continuous.prodMk (axis b).continuous).tendsto (0 : Line N)
  apply pull_two hd _ u v
  filter_upwards [ht.eventually h] with w hw
  symm
  apply hw (fun _ => quarter c)
  intro e _
  simp only [gaugeTransform,ρ.on_axis,next_arc a b c hop,mul_assoc,mul_inv_cancel,mul_one]

theorem same_colour (h : PatchLaw ρ P f) (hd : ContDiffAt ℝ 2 (readField ρ f) 0)
    (a : Fin 3) (u v : Line N) :
    hess (readField ρ f) (axis a u) (axis a v) =
      hess (readField ρ f) (axis 0 u) (axis 0 v) := by
  have p := (exchange h hd 0 1 2 (by decide) u v).symm
  have q := (exchange h hd 1 2 0 (by decide) u v).symm
  fin_cases a
  · rfl
  · exact p
  · exact q.trans p

theorem sum_colour (h : PatchLaw ρ P f) (hd : ContDiffAt ℝ 2 (readField ρ f) 0)
    (x y : Frame N) :
    hess (readField ρ f) x y =
      ∑ a, hess (readField ρ f) (axis 0 (x a)) (axis 0 (y a)) := by
  conv_lhs => rw [← sum_axis x,map_sum,sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  conv_lhs => rw [← sum_axis y,map_sum]
  rw [Finset.sum_eq_single a]
  · exact same_colour h hd a _ _
  · intro b _ hba
    exact off_diagonal h hd (Ne.symm hba) _ _
  · simp

end
end TargetLocalWard

#print axioms TargetLocalWard.exchange
#print axioms TargetLocalWard.same_colour
#print axioms TargetLocalWard.sum_colour
