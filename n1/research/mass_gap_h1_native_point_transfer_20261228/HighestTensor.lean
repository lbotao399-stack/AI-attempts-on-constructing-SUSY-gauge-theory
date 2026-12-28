import D4Bridge.HighestLine

/-! Recover the full quartic tensor and its covariance from the one-dimensional character of the subgroup preserving the reference line. -/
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

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    (A : Λ →* Module.End ℂ V) (v : V)
theorem spinor_charts (B : SpinKinematics Z.action) (x : WeylPair) :
    ∃ (t : ℂ) (g : Λ), x = t • B.matrix g (spinUnit 0) ∧
      ((∃ z, g = chartLift B false z) ∨ g = chartLift B true 0) := by
  by_cases h : x 0 = 0
  · refine ⟨x 1,chartLift B true 0,?_,Or.inr rfl⟩
    rw [lift_matrix,chart_south]
    ext i
    fin_cases i <;> simp [h]
  · refine ⟨x 0,chartLift B false (x 1 / x 0),?_,Or.inl ⟨_,rfl⟩⟩
    rw [lift_matrix,chart_north]
    ext i
    fin_cases i <;> simp [spinLine,h]
    field_simp

theorem tensor_column (h : highestLine B A v)
    {n : ℕ} {w : Fin n → List SpinEntry} {u : Fin n → V}
    (pr : ∀ g, A g v = ∑ i, spinMonomial (B.matrix g) (w i) • u i) :
    ∃ R : SpinSlots 1 5 →ₗ[ℂ] V,
      ∀ g : Λ, A g v = R (dottedQuartic (B.matrix g (spinUnit 0))) := by
  obtain ⟨a,b,X,hx⟩ := chart_terms A v pr false
  obtain ⟨p,q,Y,hy⟩ := chart_terms A v pr true
  have law (z : ℂ) (hz : z ≠ 0) :
      chartSum a b X z = (conj z)^4 • chartSum p q Y z⁻¹ := by
    rw [← hx,← hy]
    exact chart_transition A v h z hz
  let R := quarticMap (fun j => chartCoeff a b X 0 j.val)
  refine ⟨R,fun g => ?_⟩
  obtain ⟨t,r,e,f⟩ := spinor_charts B (B.matrix g (spinUnit 0))
  rw [column_scale A v h g r t e,e,dottedQuartic_scale,map_smul]
  apply congrArg ((conj t)^4 • ·)
  rcases f with ⟨z,rfl⟩ | rfl
  · rw [hx,lift_matrix,chart_north]
    exact chart_quartic law z
  · rw [hy,lift_matrix,chart_south]
    have hu : (![0,1] : WeylPair) = spinUnit 1 := by
      ext i
      fin_cases i <;> simp [spinUnit,Pi.single_apply]
    rw [hu]
    exact chart_pole law

theorem tensor_from_line (h : highestLine B A v)
    {n : ℕ} {w : Fin n → List SpinEntry} {u : Fin n → V}
    (pr : ∀ g, A g v = ∑ i, spinMonomial (B.matrix g) (w i) • u i) :
    ∃ R : SpinSlots 1 5 →ₗ[ℂ] V,
      R (dottedQuartic (spinUnit 0)) = v ∧
      ∀ g x, A g (R (dottedQuartic x)) = R (dottedQuartic (B.matrix g x)) := by
  obtain ⟨R,k⟩ := tensor_column A v h pr
  refine ⟨R,by simpa using (k 1).symm,fun g x => ?_⟩
  obtain ⟨t,r,e,_⟩ := spinor_charts B x
  rw [e,map_smul,dottedQuartic_scale,dottedQuartic_scale,map_smul,map_smul,map_smul,
    ← k,← Module.End.mul_apply,← map_mul,k, map_mul,Module.End.mul_apply]

#print axioms XuGap.NativeSchwartz.spinor_charts
#print axioms XuGap.NativeSchwartz.tensor_column
#print axioms XuGap.NativeSchwartz.tensor_from_line
end XuGap.NativeSchwartz
