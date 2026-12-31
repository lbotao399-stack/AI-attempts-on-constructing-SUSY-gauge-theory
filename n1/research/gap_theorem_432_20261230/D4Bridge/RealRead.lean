import XuGap.ChartAssembly
import XuGap.TestReality

/-! Reality is read from pairs in the original smooth domain. Only real
compact tests are used to check it at the origin. -/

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

def realReading (Z : ContinuumSector J Λ ι) (i : ι) : Prop :=
  ∀ u v, (Z.fields.form i).read 0 u v = star ((Z.fields.form i).read 0 v u)

theorem real_of_test (i : ι)
    (h : ∀ f : SpaceTest, HasCompactSupport ⇑f → (∀ x, conj (f x) = f x) →
      CoreAdjoint (Z.fields.smear i f).act (Z.fields.smear i f).act) : realReading Z i := by
  have l (u v : J.resolution.smooth) :
      OriginValue (fun f => ⟪(u:H),((Z.fields.smear i f).act v:H)⟫_ℂ)
        ((Z.fields.form i).read 0 u v) :=
    ⟨fun x => (Z.fields.form i).read x u v,(Z.fields.form i).continuous _ _,
      rfl,fun f hf => (Z.fields.sample i f hf u v).symm⟩
  intro u v
  refine tendsto_nhds_unique (l u v).bump_limit
    (((Complex.continuous_conj.tendsto _).comp (l v u).bump_limit).congr' ?_)
  filter_upwards with j
  simp only [Function.comp_apply, inner_conj_symm]
  exact h _ (spacetimeBump_compact _) (fun _ => Complex.conj_ofReal _) _ _

end XuGap.NativeSchwartz
