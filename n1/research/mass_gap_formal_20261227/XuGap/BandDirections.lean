import XuGap.CenterBand
import XuGap.UnitReading
import XuGap.RayScale
import XuGap.ScalarBound
import XuGap.CenteredBoost

/-!
# Physical spin laws yield the angular hypotheses on every energy band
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

variable {s f : V} {u y : WeylPair} {T : SpinFrame Z u y} {j : ℝ}

theorem unitNull_spin (z : ℂ) : ∃ u, spinRay u = unitNull z := by
  have a := spinRay_pos (u := spinLine z) (by
    intro e
    have e₀ := congrFun e 0
    simp [spinLine] at e₀)
  rw [spinRay_line] at a
  refine ⟨(((Real.sqrt (nullChart z 0))⁻¹:ℝ):ℂ) • spinLine z,?_⟩
  rw [spinRay_scale,inv_pow,Real.sq_sqrt a.le,spinRay_line]
  rfl

omit [CompleteSpace H] in
theorem JointSpectrum.physical_orbit (J : JointSpectrum H) (Y : ℝ → H →L[ℂ] H)
    {c : ℝ} (hc : 0 < c) :
    sliceTranslate J physicalUnit Y c = fun x => J.fullShift c x (Y c) := by
  funext x
  rw [J.fullShift_apply hc.le]
  simp only [sliceTranslate,physicalUnit,JointSpectrum.moving,mul_one,inv_one,one_smul]

variable (P : CapLift Z.action) (h : T.component C j s f)

include P h in
theorem SpinFrame.component.even_direction (a : C.HasParity false f) :
    ∃ K, ∀ E : GapScale, Nonempty (EvenDirection E j K (spinRay u)
      (fun x => J.fullShift E x (C.full s E))) := by
  obtain ⟨K,⟨A⟩⟩ := h.fixed.even_family (C.full_coherent s) (C.full_coherent f) P
    (a.inner zero_lt_one y).limit
  refine ⟨K,fun E => ?_⟩
  rw [← J.physical_orbit (C.full s) E.property.1]
  exact ⟨A.frame E E.property.1 E.property.2⟩

include P h in
theorem SpinFrame.component.odd_direction (a : C.HasParity true f) :
    ∃ K, ∀ E : GapScale, Nonempty (OddBoost E j K
      (fun x => J.fullShift E x (C.full s E))) := by
  obtain ⟨K,⟨A⟩⟩ := h.fixed.odd_family (C.full_coherent s) (C.full_coherent f) P
    (Classical.choice (a.fixed zero_lt_one)).outer
  refine ⟨K,fun E => ?_⟩
  rw [← J.physical_orbit (C.full s) E.property.1]
  exact ⟨A.frame E E.property.1 E.property.2⟩

#print axioms XuGap.unitNull_spin
#print axioms XuGap.JointSpectrum.physical_orbit
#print axioms XuGap.SpinFrame.component.even_direction
#print axioms XuGap.SpinFrame.component.odd_direction

end XuGap
