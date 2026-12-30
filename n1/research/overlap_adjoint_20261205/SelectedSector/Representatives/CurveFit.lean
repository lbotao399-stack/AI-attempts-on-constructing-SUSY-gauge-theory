import SelectedSector.RayTangent

/-! The contraction estimate transports the tangent error. In the
original trial norm the loss is at most 1/400, independently of depth. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03Ray948

open ActualU03UniformFit948 ActualU03HolomorphicFit948 ActualU03FitBounds948
open ActualU03TrajectoryResponse948 Metric Asymptotics
variable {n : ℕ} (P : OriginalFit n)

theorem phi_curve {f : ℂ → Trial n} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hb : box P.c P.R ∈ 𝓝 (f z)) :
    DifferentiableAt ℂ (fun u => phi P.c u P.delta (f u)) z := by
  let A := fun u : ℂ => f z + (u-z) • deriv f z
  let g := fun u : ℂ => phi P.c u P.delta (A u)
  have ha : A z = f z := by simp [A]
  have hg : DifferentiableAt ℂ g z := by
    apply differentiableAt_pi.mpr
    intro s
    unfold g phi
    refine DifferentiableAt.add (by fun_prop) (DifferentiableAt.sum ?_)
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact delta_affine P j (by omega) (f z) (deriv f z) hb z
  have ht : (fun u => phi P.c u P.delta (f u) - g u) =O[𝓝 z]
      (fun u => f u - f z - (u-z) • deriv f z) := by
    apply isBigO_iff.mpr
    refine ⟨1/400,?_⟩
    have hA : ContinuousAt A z := by unfold A; fun_prop
    have h' : box P.c P.R ∈ 𝓝 (A z) := by rwa [ha]
    filter_upwards [hf.continuousAt.preimage_mem_nhds hb,hA.preimage_mem_nhds h'] with u hu hv
    change ‖phi P.c u P.delta (f u) - phi P.c u P.delta (A u)‖ ≤ _
    rw [← sub_add_eq_sub_sub]
    exact actual_lip P u _ hu _ hv
  have ho := ht.trans_isLittleO (hasDerivAt_iff_isLittleO.mp hf.hasDerivAt)
  have he : g z = phi P.c z P.delta (f z) := by simp only [g,ha]
  apply HasDerivAt.differentiableAt (f' := deriv g z)
  apply hasDerivAt_iff_isLittleO.mpr
  refine (ho.add (hasDerivAt_iff_isLittleO.mp hg.hasDerivAt)).congr ?_ (fun _ => rfl)
  intro u
  dsimp only
  rw [he]
  abel

theorem iter_holomorphic (k : ℕ) : DifferentiableOn ℂ (iter P k) (targetDisk P) := by
  intro z hz
  suffices ∀ j, DifferentiableAt ℂ (iter P j) z from (this k).differentiableWithinAt
  intro j
  induction j with
  | zero => exact differentiableAt_const _
  | succ j ih => exact phi_curve P ih (iter_interior P hz j)

theorem solved_holomorphic : DifferentiableOn ℂ (solved P) (targetDisk P) := by
  refine fitted_holomorphic P (fun δ hδ => actual_self P δ ?_) (fun δ _ => actual_lip P δ)
    (iter_holomorphic P)
  exact (show ‖δ‖ < P.r 0 / 8 by simpa [targetDisk,mem_ball] using hδ).le

#print axioms XuGap.SelectedSector.phi_curve
#print axioms XuGap.SelectedSector.iter_holomorphic
#print axioms XuGap.SelectedSector.solved_holomorphic
end XuGap.SelectedSector
