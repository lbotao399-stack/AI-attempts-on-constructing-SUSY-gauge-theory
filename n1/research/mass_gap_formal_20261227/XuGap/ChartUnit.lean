import XuGap.PairUnit
import XuGap.LogPrimitive

/-!
# Removing an identity insertion from a multiplet product

Only the positive-band equality is needed for the unit. The same
calculation therefore applies to the difference of a scalar and its
fluctuation without selecting a new unit label in the field space.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {u z : WeylPair} {s a d b : V}

theorem MultipletChart.coherent (v : V) (e : GapScale) :
    CoherentSlice J e (C.scaledPoint e v) := by
  intro c d _ hd
  have he := mul_le_mul_of_nonneg_right hd e.property.1.le
  have h (p : Bool) : J.cut (c*e) * C.part p (d*e) v * J.cut (c*e) = C.part p (c*e) v :=
    physicalPoint_nested (Z.fields.form (C.label p v)) he 0
  rw [MultipletChart.scaledPoint,MultipletChart.scaledPoint,C.split,C.split,compressed,
    mul_add,add_mul,h,h]

theorem MultipletChart.both_units (h : x ≠ y) {p : Bool} (k : SingleParity F p a)
    {c : ℝ} (hc : 0 < c) :
    (PairSummable J e (C.site e x a) (J.atSite e y (J.unitSlice e)) ∧
      J.atPair e x y (C.scaledPoint e a) (J.unitSlice e) c = C.site e x a c) ∧
    (PairSummable J e (J.atSite e x (J.unitSlice e)) (C.site e y a) ∧
      J.atPair e x y (J.unitSlice e) (C.scaledPoint e a) c = C.site e y a c) := by
  let r := ‖y-x‖/16
  have ht := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  have hr : 0 < r := by unfold r; positivity
  let b' : ContDiffBump (0:ℝ) := ⟨r/2,r,by positivity,by linarith⟩
  have hs : 6*(r+b'.rOut) < ‖y-x‖ := by change 6*(r+r) < _; unfold r; linarith
  let D := C.approx k e hr
  let U := FieldApprox.unit Z e r
  exact ⟨⟨D.summable U hs,D.unit_right (C.coherent a e) hs hc⟩,
    ⟨U.summable D hs,D.unit_left (C.coherent a e) hs hc⟩⟩

def MultipletChart.Centered (s f : V) (v : ℂ) : Prop :=
  ∀ c : ℝ, 0 < c → C.full s c = C.full f c + v • J.cut c

theorem MultipletChart.at_center {v : ℂ} (h : C.Centered s d v) (x : Spatial)
    (c : ℝ) (hc : 0 < c) :
    C.site e x s c = (C.site e x d + v • J.atSite e x (J.unitSlice e)) c := by
  simp only [C.site_eq,JointSpectrum.atSite,MultipletChart.scaledPoint,
    h _ (mul_pos hc e.property.1),map_add,map_smul,Pi.add_apply,Pi.smul_apply,
    JointSpectrum.unitSlice]

#print axioms XuGap.MultipletChart.coherent
#print axioms XuGap.MultipletChart.both_units
#print axioms XuGap.MultipletChart.at_center

end XuGap
