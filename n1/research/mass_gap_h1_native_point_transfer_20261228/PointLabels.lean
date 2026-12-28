import D4Bridge.PointDetect
import D4Bridge.TestCoverage
import XuGap.LorentzCoreMap

/-! A single full point representative per continuum label gives the same compact test on the common domain. The finite field transformations stay inside the chart. -/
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

def pointLabels (C : MultipletChart Z F) : Prop :=
  ∀ i, ∃ v, ∀ a b, C.point v a b = (Z.fields.form i).read 0 a b

theorem origin_label {v : V} {i : ι}
    (h : ∀ a b, C.point v a b = (Z.fields.form i).read 0 a b)
    {f : SpaceTest} (hf : HasCompactSupport ⇑f) :
    (Z.fields.smear i f).act = C.readTest false f v + C.readTest true f v := by
  apply LinearMap.ext
  intro b
  apply ext_inner_left ℂ
  intro a
  have lab (p : Bool) : C.readTest p f v = (Z.fields.smear (C.label p v) f).act :=
    C.sample f hf p v
  have e (x : Momentum) : (Z.fields.form i).read x a b =
      (Z.fields.form (C.label false v)).read x a b +
      (Z.fields.form (C.label true v)).read x a b := by
    rw [← Z.translate i x (-x),← Z.translate (C.label false v) x (-x),
      ← Z.translate (C.label true v) x (-x),add_neg_cancel]
    exact (h _ _).symm
  rw [lab,lab,LinearMap.add_apply,inner_add_right]
  have m (j : ι) :
      ⟪a,(Z.fields.smear j f).act b⟫_ℂ = ∫ x, f x * (Z.fields.form j).read x a b :=
    Z.fields.sample j f hf a b
  have integrable (j : ι) : Integrable (fun x => f x * (Z.fields.form j).read x a b) :=
    (f.continuous.mul ((Z.fields.form j).continuous a b)).integrable_of_hasCompactSupport
      (hf.mul_right)
  rw [m,m,m,← integral_add (integrable _) (integrable _)]
  simp only [e,mul_add]

theorem tests_of_points (h : pointLabels C) : coversTests C := by
  intro i f hf
  obtain ⟨v,hv⟩ := h i
  rw [origin_label hv hf]
  exact Submodule.add_mem _
    (Submodule.subset_span ⟨false,f,v,hf,Set.Subset.rfl,rfl⟩)
    (Submodule.subset_span ⟨true,f,v,hf,Set.Subset.rfl,rfl⟩)

theorem point_mixture (h : pointLabels C) (g : Λ) (i : ι) :
    ∃ v : V, ∀ a b, C.point v (Z.action.transform g a) (Z.action.transform g b) =
      (Z.fields.form i).read 0 a b := by
  choose x hx using h
  refine ⟨(Z.mix g i).sum fun j c => c • x j,fun a b => ?_⟩
  rw [Z.transform g i 0,map_zero]
  let u := Z.action.transform g a
  let w := Z.action.transform g b
  change C.formAt u w ((Z.mix g i).sum fun j c => c • x j) = _
  simp only [Finsupp.sum,map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun t => Z.mix g i j * t) (hx j u w))

theorem point_closed (h : pointLabels C) (g : Λ) (v : V) :
    ∃ w : V, C.contravariant g v w := by
  obtain ⟨x,hx⟩ := point_mixture h g (C.label false v)
  obtain ⟨y,hy⟩ := point_mixture h g (C.label true v)
  refine ⟨x+y,fun a b => ?_⟩
  rw [C.point_add,hx,hy]
  rfl

#print axioms XuGap.NativeSchwartz.pointLabels
#print axioms XuGap.NativeSchwartz.origin_label
#print axioms XuGap.NativeSchwartz.tests_of_points
#print axioms XuGap.NativeSchwartz.point_mixture
#print axioms XuGap.NativeSchwartz.point_closed
end XuGap.NativeSchwartz
