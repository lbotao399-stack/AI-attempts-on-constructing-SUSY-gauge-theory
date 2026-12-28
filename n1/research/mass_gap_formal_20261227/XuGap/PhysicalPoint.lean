import XuGap.InnerRadius
import XuGap.HighSpan
import XuGap.LineFrame

/-!
# Reference-unit point fields on every positive cut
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


variable {C} {s a d b f w : V} {u v : WeylPair} {p : Bool} {r t c j : ℝ}
    {T : SpinFrame Z u v}

theorem MultipletChart.at_unit (C : MultipletChart Z F) (s : V) :
    C.scaledPoint physicalUnit s = C.full s := by
  funext c
  simp only [scaledPoint,physicalUnit,mul_one]

theorem MultipletChart.full_coherent (C : MultipletChart Z F) (s : V) :
    CoherentSlice J physicalUnit (C.full s) := by
  rw [← C.at_unit s]
  exact C.coherent s physicalUnit

theorem MultipletChart.HasParity.uniform_zero (h : C.HasParity p s) :
    LowComponent C p s 0 := by
  let A := Z.fields.form (C.label p s)
  refine ⟨h,le_rfl,fieldConstant A*2^fieldDegree A,fun E he hl => ?_⟩
  rw [Real.rpow_zero,mul_one,C.single h.1]
  exact (physicalPoint_bound A he.le 0).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+E ≤ 2) _) (fieldConstant_nonneg A))

theorem MultipletChart.HasParity.fixed (h : C.HasParity p s) (hr : 0 < r) :
    Nonempty (FieldApprox Z physicalUnit r p (C.full s)) := by
  obtain ⟨a,_⟩ := h.approx physicalUnit hr
  rw [C.at_unit] at a
  exact ⟨a⟩

theorem MultipletChart.HasParity.inner (h : C.HasParity false s)
    (hr : 0 < r) (u : WeylPair) : InnerApprox Z r u (C.full s) := by
  obtain ⟨A⟩ := (h.polarQ u).fixed hr
  obtain ⟨B⟩ := (h.polarBar (conj u)).fixed hr
  refine ⟨⟨A.congr ?_⟩,⟨B.congr ?_⟩⟩
  · intro c hc
    rw [C.polar_Q h.1 u hc.le,variationSlice,Z.reference_Q]
  intro c hc
  rw [C.polar_bar h.1 (conj u) hc.le,variationSlice,Z.reference_bar,starRingEnd_self_apply]

theorem SpinFrame.component.fixed (h : T.component C j s f) : T.unitTurn j (C.full s) (C.full f) := by
  intro E
  rw [← C.at_unit s,← C.at_unit f]
  exact (h E).slice physicalUnit

theorem SpinFrame.component.high (h : T.component C j s f)
    (hf : C.HasParity true f) (hj : 3/2 ≤ j) :
    C.full s ∈ oddPrimitives Z := by
  apply Submodule.subset_span
  exact ⟨⟨u,v,T,1,C.full f,C.full_coherent s,C.full_coherent f,
    (Classical.choice (hf.fixed zero_lt_one)).outer,j,hj,h.fixed⟩⟩

#print axioms XuGap.MultipletChart.at_unit
#print axioms XuGap.MultipletChart.full_coherent
#print axioms XuGap.MultipletChart.HasParity.uniform_zero
#print axioms XuGap.MultipletChart.HasParity.fixed
#print axioms XuGap.MultipletChart.HasParity.inner
#print axioms XuGap.SpinFrame.component.fixed
#print axioms XuGap.SpinFrame.component.high

end XuGap
