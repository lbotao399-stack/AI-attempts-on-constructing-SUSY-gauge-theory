import D4Bridge.MeasuredNames

/-! Recover a point representative from equality on both parity components of every compact smear. No common cutoff or operator limit is required. -/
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


theorem point_of_sum {v : V} {i : ι} (h : ∀ f : SpaceTest, HasCompactSupport ⇑f →
    C.readTest false f v + C.readTest true f v = (Z.fields.smear i f).act)
    (a b : J.resolution.smooth) : C.point v a b = (Z.fields.form i).read 0 a b := by
  have z : OriginValue (fun f => ⟪a,(Z.fields.smear i f).act b⟫_ℂ)
      ((Z.fields.form i).read 0 a b) := by
    refine ⟨fun x => (Z.fields.form i).read x a b,
      (Z.fields.form i).continuous _ _,rfl,?_⟩
    exact fun f hf => (Z.fields.sample i f hf a b).symm
  apply ((C.part_value a b false v).plus (C.part_value a b true v)).eq z
  intro f hf
  rw [← h f hf,LinearMap.add_apply,inner_add_right]

theorem names_of_sign (σ : Module.End ℂ V)
    (hs : ∀ t p v, F.smear t p (σ v) = if p then -F.smear t p v else F.smear t p v)
    (h : C.exhausts) : pointLabels C := by
  intro i
  obtain ⟨v,hv⟩ := h i
  have law (p : Bool) (f : SpaceTest) :
      C.readTest p f (σ v) = if p then -C.readTest p f v else C.readTest p f v := by
    cases p <;> simp [MultipletChart.readTest,hs,add_comm]
  refine ⟨(1/2:ℂ) • (v + if Z.fields.parity i then -σ v else σ v),?_⟩
  apply point_of_sum
  intro f hf
  rw [← hv f hf]
  cases Z.fields.parity i <;> simp only [Bool.false_eq_true,if_false,if_true,map_smul,
    map_add,map_neg,law] <;> module

#print axioms XuGap.NativeSchwartz.point_of_sum
#print axioms XuGap.NativeSchwartz.names_of_sign
end XuGap.NativeSchwartz
