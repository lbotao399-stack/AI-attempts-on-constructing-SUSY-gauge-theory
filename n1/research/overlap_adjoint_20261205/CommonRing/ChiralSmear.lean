import XuGap.ChartTrajectory
import CommonRing.ChiralProduct
import XuGap.PointFirst
import XuGap.ChartActions
import XuGap.WeightVacuum

/-! Both insertions are actual compact smears of the same anomaly scalar. -/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 1800000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F) {s : V} (sc : PointScalar F s)
local notation "Ω" => Z.fields.vacuum

include sc in
theorem chiral_smear_closed (f : SpaceTest) (hf : HasCompactSupport (⇑f : Momentum → ℂ)) (i : Fin 2) :
    Z.fields.susy.dotted i false (Z.fields.smear (C.label false s) f).act = 0 := by
  have h : C.readTest false f s = (Z.fields.smear (C.label false s) f).act := C.sample f hf _ _
  rw [← h,← C.readBar,sc.closed,map_zero]

include sc in
theorem chiral_smear_mean (f : SpaceTest) (hf : HasCompactSupport (⇑f : Momentum → ℂ)) :
    ⟪(Ω:H),((Z.fields.smear (C.label false s) f).act Ω : H)⟫_ℂ =
      (∫ x, f x) * C.mean s := by
  have hv (x : Momentum) : J.translate x Ω = Ω := Subtype.ext (Z.move_vac x)
  have he (x : Momentum) : (Z.fields.form (C.label false s)).read x Ω Ω = C.mean s := by
    have h := Z.translate (C.label false s) 0 x Ω Ω
    simpa only [zero_add,hv] using h.trans (C.even_entry sc.even Ω Ω).symm
  rw [Z.fields.sample _ _ hf]
  simp_rw [he]
  exact integral_mul_const _ _

include sc in
theorem chiral_smear_pair (f g : SpaceTest)
    (hf : HasCompactSupport (⇑f : Momentum → ℂ)) (hg : HasCompactSupport (⇑g : Momentum → ℂ)) :
    ⟪(Ω:H),((Z.fields.smear (C.label false s) f).act
      ((Z.fields.smear (C.label false s) g).act Ω) : H)⟫_ℂ =
      ((∫ x, f x) * (∫ x, g x)) * (C.mean s)^2 := by
  rw [chiral_pair Z _ _ (chiral_smear_closed C sc f hf) (chiral_smear_closed C sc g hg),
    chiral_smear_mean C sc f hf,chiral_smear_mean C sc g hg]
  ring

theorem vacuum_bar (w : V) (i : Fin 2) : C.mean (F.bar i w) = 0 := by
  have h (p : Bool) :
      (Z.fields.form (C.label (!p) (F.bar i w))).read 0 Ω Ω = 0 := by
    apply (C.part_value Ω Ω (!p) (F.bar i w)).eq OriginValue.empty
    intro f _
    rw [C.readBar,Superalgebra.dotted,rotatedAction,LinearMap.smul_apply]
    cases p <;> simp only [gradedAction_even,gradedAction_odd,
      LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,
      inner_smul_right,inner_add_right,inner_sub_right,← Z.fields.susy.adj,
      (Z.vacuum_susy i).1,(Z.vacuum_susy i).2,inner_zero_left,map_zero,inner_zero_right,
      zero_sub,neg_zero,zero_add,mul_zero]
  exact (congrArg₂ (· + ·) (h true) (h false)).trans (zero_add _)

#print axioms XuGap.NativeSchwartz.chiral_smear_closed
#print axioms XuGap.NativeSchwartz.chiral_smear_mean
#print axioms XuGap.NativeSchwartz.chiral_smear_pair
#print axioms XuGap.NativeSchwartz.vacuum_bar
end XuGap.NativeSchwartz
