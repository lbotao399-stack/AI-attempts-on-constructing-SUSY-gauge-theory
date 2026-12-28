import XuGap.TestReality
import XuGap.ChartAssembly
import XuGap.HookStress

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

theorem real_of_chart {i : ι} {M : V →ₛₗ[starRingEnd ℂ] V} {v : V}
    (k : C.realTests) (h : FieldDagger F M) (r : C.represents i v) (a : M v = v) :
    realReading Z i := by
  apply real_of_test
  intro f hf hr
  rw [← r f hf]
  simp only [MultipletChart.readTest,LinearMap.add_apply,LinearMap.smul_apply,
    k f hf hr,smul_zero,add_zero]
  have t (p : Bool) : CoreAdjoint (F.smear (C.test f).1 p v) (F.smear (C.test f).1 p v) :=
    by simpa only [a] using h.adj (C.test f).1 p v
  exact (t false).add (t true)

theorem cartesian_real_read {i : TripleIndex → ι} {U : SpinStress V} {κ : ℝ} {l : ℂ}
    {M : V →ₛₗ[starRingEnd ℂ] V} (k : C.realTests)
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hl : l = Complex.I ∨ l = -Complex.I)
    (m : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2)) :
    ∀ p, realReading Z (i p) :=
  fun p => real_of_chart k h (m p) (h.tensor ht hl _ _ _ _)

#print axioms XuGap.NativeSchwartz.realReading
#print axioms XuGap.NativeSchwartz.real_of_test
#print axioms XuGap.NativeSchwartz.real_of_chart
#print axioms XuGap.NativeSchwartz.cartesian_real_read
end XuGap.NativeSchwartz
