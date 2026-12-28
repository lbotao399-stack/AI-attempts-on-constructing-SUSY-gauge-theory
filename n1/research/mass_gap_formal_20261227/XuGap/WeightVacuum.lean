import XuGap.BandDirections
import XuGap.ScalarFrame

/-!
# The physical vacuum term in scalar and positive-weight fields
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable {s one f : V} {u y : WeylPair} {T : SpinFrame Z u y} {j : ℝ} {v : ℂ}

theorem SpinFrame.component.vacuum (h : T.component C j s f) (hj : 0 < j) :
    C.point s Z.fields.vacuum Z.fields.vacuum = 0 := by
  have a (g : Λ) : Z.action.transform g Z.fields.vacuum = Z.fields.vacuum :=
    Subtype.ext (Z.fixed g)
  have b (E : GapScale) := h E Z.fields.vacuum Z.fields.vacuum
  simp only [a] at b
  let r : GapScale := ⟨1/2,by norm_num,by norm_num⟩
  have c : boostFactor (r:ℝ) j ≠ 1 := by
    have t : 0 < Real.log (1/(r:ℝ))*j := mul_pos (Real.log_pos (by norm_num [r])) hj
    rw [boostFactor,Ne,Complex.ofReal_eq_one,Real.exp_eq_one_iff]
    exact t.ne'
  have k := (b r).symm.trans (b physicalUnit)
  rw [show boostFactor (physicalUnit:ℝ) j = 1 by simp [physicalUnit,boostFactor],
    ← sub_eq_zero,← sub_mul] at k
  exact (mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr c)

theorem MultipletChart.even_entry (C : MultipletChart Z F)
    (h : SingleParity F false s) (i l : J.resolution.smooth) :
    C.point s i l = (Z.fields.form (C.label false s)).read 0 i l := by
  refine add_eq_left.mpr ?_
  apply (C.part_value i l true s).eq OriginValue.empty
  intro g _
  have t : ∀ f, F.smear f true s = 0 := h
  simp only [readTest,LinearMap.add_apply,LinearMap.smul_apply,t,smul_zero,add_zero,
    LinearMap.zero_apply,inner_zero_right]

theorem MultipletChart.zero_fluctuation (k : ScalarIdentity F one) (a : C.normalizedUnit one)
    (h : C.point s Z.fields.vacuum Z.fields.vacuum = v) :
    C.point (s-v • one) Z.fields.vacuum Z.fields.vacuum = 0 := by
  rw [sub_eq_add_neg,← neg_smul,C.point_add,C.point_scale,C.unit_entry k a,h,
    inner_self_eq_norm_sq_to_K]
  change v + -v * (↑‖(Z.fields.vacuum : H)‖ : ℂ)^2 = 0
  simp [Z.fields.normalized]

#print axioms XuGap.SpinFrame.component.vacuum
#print axioms XuGap.MultipletChart.even_entry
#print axioms XuGap.MultipletChart.zero_fluctuation

end XuGap
