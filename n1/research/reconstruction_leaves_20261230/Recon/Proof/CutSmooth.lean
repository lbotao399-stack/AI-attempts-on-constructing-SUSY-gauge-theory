import Recon.Proof.LimitBox
import Recon.Proof.CutDeriv

/-! # Node `CutSmooth` of `Stmt/TimeCut.lean` -/

noncomputable section
open scoped ContDiff SchwartzMap Topology
open Filter Function Metric GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel

namespace Recon.Smooth

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

theorem cut_contDiff {k : ℕ} {W : Multil k} {m : ℕ} (hW : BddBy W m) (j : Fin k) (n : E4) (N : ℕ) :
    ∀ f : Fin k → Test, ContDiff ℝ N fun t : ℝ => W (cut j (t • n) f) := by
  induction N with
  | zero => exact fun f => contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (cutDeriv k W m hW j n f t).continuousAt)
  | succ N ih =>
    intro f
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (cutDeriv k W m hW j n f t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun t : ℝ => W (cut j (t • n) f)) = _ from funext fun t => (cutDeriv k W m hW j n f t).deriv]
    exact (ContDiff.sum fun i _ => ih _).neg

/-- Near ordered tests the limit is a bounded multilinear functional. -/
theorem exists_near (hA : Leaves R z D) (s : Selection R) {k : ℕ} (V : Fin k → Label) {f : Fin k → Test} (hf : TimeOrdered f) :
    ∃ (W : Multil k) (m : ℕ) (δ : ℝ), BddBy W m ∧ 0 < δ ∧ ∀ g : Fin k → Test, (∀ j, tsupport (g j) ⊆ cthickening δ (tsupport (f j))) → W g = s.S k V g := by
  obtain ⟨δ, hδ, ho⟩ := exists_margin (K := fun j => tsupport (f j)) (fun j => hf.1 j) hf.2
  choose χ h1 h2 using fun j => exists_cutoff (hf.1 j) hδ
  have cK : ∀ j, IsCompact (cthickening δ (tsupport (f j))) := fun j => (hf.1 j).isCompact.cthickening
  obtain ⟨m, C, hb⟩ := limitBox hA s k V _ cK ho
  have of : ∀ g : Fin k → Test, (∀ j, tsupport (g j) ⊆ cthickening δ (tsupport (f j))) → TimeOrdered g := fun g hg =>
    ⟨fun j => (cK j).of_isClosed_subset (isClosed_tsupport _) (hg j), fun i j l x hx y hy => ho i j l x (hg i hx) y (hg j hy)⟩
  have hm := limitMulti (R := R) s k
  obtain ⟨W, m', hW, e⟩ := extend_of (s.S k V) _ C m χ h1 hb (fun g a x x' h h' => hm.addR V g a x x' (of _ h) (of _ h')) fun g a c x h => hm.smulR V g a c x (of _ h)
  exact ⟨W, m', δ / 2, hW, half_pos hδ, fun g hg => e g fun j x hx => h2 j x (hg j (subset_tsupport _ hx))⟩

theorem cutSmooth (hA : Leaves R z D) : CutSmooth R := by
  intro s k V f hf j n
  obtain ⟨W, m, δ, hW, hδ, e⟩ := exists_near hA s V hf
  have sm : ContDiffAt ℝ ∞ (fun t : ℝ => W (cut j (t • n) f)) 0 := (contDiff_infty.2 fun N => cut_contDiff hW j n N f).contDiffAt
  refine sm.congr_of_eventuallyEq ?_
  have nb : ∀ᶠ t : ℝ in 𝓝 0, |t| * ‖n‖ ≤ δ := by
    have : Continuous fun h : ℝ => |h| * ‖n‖ := by fun_prop
    exact (this.tendsto' 0 0 (by simp)).eventually_le_const hδ
  filter_upwards [nb] with t ht
  refine (e _ fun i => ?_).symm
  unfold cut
  split_ifs with h
  · intro x hx
    rw [tsupport_shiftT] at hx
    refine closedBall_subset_cthickening (show x - t • n ∈ tsupport (f i) from hx) δ ?_
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel, norm_smul]; exact ht
  · exact self_subset_cthickening _

end Recon.Smooth
