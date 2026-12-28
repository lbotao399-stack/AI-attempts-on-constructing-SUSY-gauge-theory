import XuGap.CurrentUnit
import XuGap.PhysicalHigh
import XuGap.UnitWilson

/-!
# The scalar direction on the full energy band from the same dotted charge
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

variable {u z : WeylPair} {s one : V} (h : PointScalar F s) (k : ScalarIdentity F one)
    (C : MultipletChart Z F) (v : ℂ)

include h k in
theorem PointScalar.shift_derivative (d : (conj u) 0 * z 1 - (conj u) 1 * z 0 = 1)
    {E : ℝ} (he : 0 < E) (x : Momentum) :
    HasLineDerivAt ℝ (fun y => J.fullShift E y (C.full (s-v • one) E))
      (bandAct (Z.spinBandBar E (conj z)) true
        (J.fullShift E x (C.full (F.rayCurrent u) E))) x (spinRay u) := by
  have m : bandAct (Z.spinBandBar E (conj z)) true (C.full (F.rayCurrent u) E) =
      J.rayAct u E (C.full (s-v • one) E) := by
    rw [← C.polar_bar (F.current_odd u) z he.le,h.ray_first d,
      ← C.derivative_read he,k.direction_sub]
  have r := Z.shift_null he u (C.full (s-v • one) E) x
  simp only [← Z.same_shift he]
  rw [← Z.shift_charge (Z.spin_family (conj z)).2 he, m,JointSpectrum.rayAct,
    Z.shift_charge ((Z.ray_family u).scale descentPhase) he]
  exact r

variable {C} (j : ∀ i k, C.HasParity false (F.J i k))
    (a : C.axialFrames) (P : CapLift Z.action)

include h k j a P in
theorem PointScalar.directions (w : ℂ) :
    ∃ K, ∀ E : GapScale, Nonempty (ScalarDirection E K (unitNull w)
      (fun x => J.fullShift E x (C.full (s-v • one) E))) := by
  obtain ⟨t,ht⟩ := unitNull_spin w
  have r : spinRay t 0 = 1 := by rw [ht,unitNull_time]
  have c := spinRay_conj_one _ r
  have e := spinPartner_det c
  have b := spinRay_conj_one _ (spinPartner_unit c)
  obtain ⟨K,hK⟩ := MultipletChart.current_boost j a P r
  rw [← ht]
  refine ⟨K,fun E => ?_⟩
  obtain ⟨o⟩ := hK E
  exact ⟨⟨_,_,(Z.spin_cost E.property.1.le b).2,J.full_regular E.property.1.le _,
    h.shift_derivative k C v e E.property.1,o⟩⟩

#print axioms XuGap.PointScalar.shift_derivative
#print axioms XuGap.PointScalar.directions

end XuGap
