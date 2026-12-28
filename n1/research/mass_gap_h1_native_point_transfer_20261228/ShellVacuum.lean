import D4Bridge.OddComponent

/-! The same shell estimate gives the coarse annular bound and the
projected vacuum limit. The cutoff at the center is removed first. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)

variable {x : V} {d : ℝ}
    (hx : ∀ f, F.smear f false x = 0)
    (hz : ∀ E : ℝ, 0 < E → E ≤ 1/8 → x ∈ vanishingReads Z.shell C.full E)
    (ht : ShellEstimate J.interior Z.fields.vacuum 1 d (3/2)
      (lowShell (Z.shell.read centerRing.test (C.full x))))

include hz ht in
theorem shell_and_vacuum :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ E : ℝ, 0 < E → E ≤ 1/8 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖Z.shell.read centerRing.test (C.full x) E t‖ ≤ K*E^d*t^((3:ℝ)/2)) ∧
    Tendsto (fun E => ‖J.interior E (C.full x E Z.fields.vacuum)‖ / E^d)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := ht.bound
  have k (E : ℝ) (he : 0 < E) (hu : E ≤ 1/8) (t : ℝ) (h : 0 < t) (u : t ≤ 1) :
      ‖Z.shell.read centerRing.test (C.full x) E t‖ ≤ K*E^d*t^((3:ℝ)/2) := by
    have a := hb E he (by linarith) t h u
    rwa [lowShell_apply,if_pos hu] at a
  refine ⟨⟨K,hK,k⟩,?_⟩
  have b : OuterBands Z.shell (C.full x) :=
    Z.shell_agrees.outer (fun e _ _ => C.in_band x e)
  apply b.strict_real d (fun E he hu => hz E he hu) hK k
    (fun _ he => Z.jointInterior.contract he)
  intro t h u
  refine (ht.strict t h u).congr' ?_
  filter_upwards [low_energy] with E he
  rw [lowShell_apply,if_pos he.2]

include hx hz ht in
theorem shell_small : SmallAnnuli (Z.fields.form (C.label true x)) d := by
  obtain ⟨K,hK,h⟩ := (shell_and_vacuum C hz ht).1
  refine ⟨K,hK,fun E he hu => ⟨?_,?_⟩⟩
  · have a : Tendsto (Z.shell.innerCut (C.full x) E) atTop (𝓝 0) := hz E he hu
    refine a.congr' (Eventually.of_forall fun i => ?_)
    rw [ShellTranslations.innerCut,chart_local_read C hx _ he,← shrink_product E]
  intro t hp ht'
  rw [← chart_local_read C hx _ he]
  exact h E he hu t hp ht'

#print axioms XuGap.NativeSchwartz.shell_and_vacuum
#print axioms XuGap.NativeSchwartz.shell_small
end XuGap.NativeSchwartz
