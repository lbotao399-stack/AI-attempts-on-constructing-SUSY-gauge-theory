import XuGap.ActualU03HolomorphicFit948
import XuGap.ActualU03FitBounds948

/-! From line holomorphy of the original corrections to their action on
the tangent of a Picard iterate. No joint holomorphy assumption. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03Ray948

open ActualU03UniformFit948 ActualU03HolomorphicFit948 ActualU03FitBounds948
open ActualU03TrajectoryResponse948 Metric Asymptotics
variable {n : ℕ} (P : OriginalFit n)

theorem fit_slack {b : Trial n} (hb : b ∈ box P.c P.R)
    {z : ℂ} (hz : ‖z‖ ≤ P.r 0/8) (s : Fin (n+1)) :
    ‖phi P.c z P.delta b s - P.c s‖ ≤ P.r 0/8 + (P.r s.val - P.r 0)/4 := by
  have he : phi P.c z P.delta b s - P.c s =
      z + ∑ j ∈ Finset.range s.val, P.delta b j := by unfold phi; abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add hz ((norm_sum_le _ _).trans
    ((Finset.sum_le_sum ?_).trans (P.step s))))
  intro j hj
  have hjn := Finset.mem_range.mp hj
  apply P.bound j (by omega)
  intro t _
  exact (hb t).trans_lt (by change P.r t.val < 3 * P.r t.val; linarith only [P.pos t.val])

theorem box_nhds {b : Trial n} (h : ∀ s, ‖b s - P.c s‖ < P.R s) :
    box P.c P.R ∈ 𝓝 b := by
  change ∀ᶠ u : Trial n in 𝓝 b, ∀ s, ‖u s - P.c s‖ ≤ P.R s
  refine eventually_all.mpr fun s => ?_
  have he : Continuous (fun u : Trial n => ‖u s - P.c s‖) :=
    ((continuous_apply s).sub continuous_const).norm
  have hh : ∀ᶠ u in 𝓝 b, ‖u s - P.c s‖ < P.R s :=
    (he.tendsto b).eventually (gt_mem_nhds (h s))
  exact hh.mono fun _ ht => ht.le

theorem iter_interior {z : ℂ} (hz : z ∈ targetDisk P) (k : ℕ) :
    box P.c P.R ∈ 𝓝 (iter P k z) := by
  have hδ : ‖z‖ ≤ P.r 0 / 8 := (show ‖z‖ < P.r 0 / 8 by
    simpa [targetDisk,mem_ball] using hz).le
  apply box_nhds P
  intro s
  cases k with
  | zero => simpa [iter,OriginalFit.R] using P.pos s.val
  | succ k =>
    have hb := iter_box P z hδ (actual_self P z hδ) k
    rw [iter]
    exact (fit_slack P hb hδ s).trans_lt (by
      change _ < P.r s.val
      linarith only [P.pos 0,P.pos s.val])

theorem delta_affine (j : ℕ) (hj : j < n) (b v : Trial n) (hb : box P.c P.R ∈ 𝓝 b)
    (z : ℂ) :
    DifferentiableAt ℂ (fun u : ℂ => P.delta (b + (u-z) • v) j) z := by
  by_cases hv : v = 0
  · simp only [hv,smul_zero,add_zero]
    exact differentiableAt_const _
  have ht : Tendsto (fun t : ℂ => b + t • v) (𝓝 0) (𝓝 b) := by
    simpa using (show Continuous (fun t : ℂ => b + t • v) by fun_prop).tendsto 0
  obtain ⟨t,htb,ht0⟩ := ((ht.eventually (show ∀ᶠ u in 𝓝 b, u ∈ box P.c P.R from hb)
    |>.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ u : ℂ in 𝓝[≠] 0, u ≠ 0 from self_mem_nhdsWithin)).exists
  have ne : b + t • v ≠ b := by simpa using smul_ne_zero ht0 hv
  have h := P.hol j hj b (mem_of_mem_nhds hb) (b + t • v) htb 0 (by simp) ne
  have hr : 0 < P.r (j+1) / ‖b + t • v - b‖ :=
    div_pos (P.pos _) (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  have hd := h.differentiableAt isOpen_ball (mem_ball_self hr)
  have he : DifferentiableAt ℂ (fun u : ℂ => (u-z)/t) z := by fun_prop
  have hd' : DifferentiableAt ℂ (fun w => P.delta (ray b (b + t • v) w) j)
      ((z-z)/t) := by simpa using hd
  have hh := hd'.comp z he
  simpa only [Function.comp_def,ray,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ ht0] using hh

#print axioms XuGap.SelectedSector.fit_slack
#print axioms XuGap.SelectedSector.box_nhds
#print axioms XuGap.SelectedSector.iter_interior
#print axioms XuGap.SelectedSector.delta_affine
end XuGap.SelectedSector
