import PatchGap.Samples

/-! The connector average is smooth on the whole auxiliary domain. The physical uniqueness and positive-radius conclusions are local at zero. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]
variable {T I : Type} [Fintype T] [Fintype I]
variable (b : Bond S T I)

theorem smooth_frame (r x : S) : ContDiff ℝ ∞
    (fun p : Pairs S => fundamental (frame r p x)) :=
  link_analytic.of_le le_top |>.comp ((contDiff_apply ℝ _ x).comp (smooth_angles r))

theorem Bond.smooth_sample (i : I) : ContDiff ℝ ∞ (fun p => b.sample p i) := by
  have a : ContDiff ℝ ∞ (fun p : Input S T I => 1 + p.2.2 i) :=
    contDiff_const.add ((contDiff_apply ℝ _ i).comp (contDiff_snd.comp contDiff_snd))
  have l := (smooth_frame b.r (b.left i)).comp (contDiff_fst (E := Pairs S) (F := Pairs T × (I → Mat2)))
  have r : ContDiff ℝ ∞ (fun p : Input S T I => fundamental (frame b.s p.2.1 (b.right i))) :=
    (smooth_frame b.s (b.right i)).comp (contDiff_fst.comp contDiff_snd)
  exact (l.mul a).mul (adj.contDiff.comp r)

theorem Bond.smooth_mean : ContDiff ℝ ∞ b.mean :=
  ContDiff.sum fun i _ => (contDiff_const (c := b.w i)).smul (b.smooth_sample i)

theorem Bond.protected : ∀ᶠ p in 𝓝 (0 : Input S T I),
    0 < squared (b.mean p) ∧
    (paired p.1 → frame b.r p.1 b.r = 1 ∧ minimal p.1 (frame b.r p.1) ∧
      ∀ h, h b.r = 1 → minimal p.1 h → h = frame b.r p.1) ∧
    (paired p.2.1 → frame b.s p.2.1 b.s = 1 ∧ minimal p.2.1 (frame b.s p.2.1) ∧
      ∀ h, h b.s = 1 → minimal p.2.1 h → h = frame b.s p.2.1) := by
  have a : Tendsto b.mean (𝓝 0) (𝓝 1) := by
    have a := b.smooth_mean.continuous.tendsto 0
    rw [mean_origin] at a
    exact a
  have l : Tendsto (fun p : Input S T I => p.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have r : Tendsto (fun p : Input S T I => p.2.1) (𝓝 0) (𝓝 0) :=
    (continuous_fst.comp continuous_snd).tendsto _
  exact (a.eventually positive_near).and ((l.eventually (attain b.r)).and (r.eventually (attain b.s)))

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.smooth_frame
#print axioms XuGap.PatchGap.Bond.smooth_sample
#print axioms XuGap.PatchGap.Bond.smooth_mean
#print axioms XuGap.PatchGap.Bond.protected
