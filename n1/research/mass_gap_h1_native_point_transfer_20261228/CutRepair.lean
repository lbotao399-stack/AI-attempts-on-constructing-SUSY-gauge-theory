import D4Bridge.CutPerturbation

/-! Pass a finite sum of decaying field corrections through a common integer-cut estimate. The order may increase and the exponent stays positive. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}


variable {M : ℝ → ℝ → H →L[ℂ] H} {K K' : ℝ → V} {f : ℝ → ℂ}

theorem shift_cut {u : ℝ → V} (hu : u ∈ decayingSpan V) (C : MultipletChart Z F)
    (M : ℝ → ℝ → H →L[ℂ] H) :
    ∀ (z : ℂ) (K : ℝ → V), CutRemainder C M K → CutRemainder C M (K - z • u) := by
  unfold decayingSpan at hu
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,ha,x,rfl⟩ := h
    intro z K hK
    have eq : K - z • (fun t => a t • x) = fun t => K t - a t • (z • x) := by
      funext t
      exact congrArg (fun y => K t - y) (smul_comm z (a t) x)
    rw [eq]
    exact cut_perturbation hK ha _
  | zero =>
    intro z K hK
    simpa using hK
  | add f g _ _ hf hg =>
    intro z K hK
    rw [smul_add,← sub_sub]
    exact hg z _ (hf z _ hK)
  | smul c _ _ ih =>
    intro z K hK
    rw [smul_smul]
    exact ih _ K hK

theorem cut_repair (h : CutRemainder C M K)
    (q : (fun t => K t - K' t) ∈ decayingSpan V) : CutRemainder C M K' := by
  change K - K' ∈ decayingSpan V at q
  simpa only [one_smul,sub_sub_cancel] using shift_cut q C M 1 K h

#print axioms XuGap.NativeSchwartz.shift_cut
#print axioms XuGap.NativeSchwartz.cut_repair
end XuGap.NativeSchwartz
