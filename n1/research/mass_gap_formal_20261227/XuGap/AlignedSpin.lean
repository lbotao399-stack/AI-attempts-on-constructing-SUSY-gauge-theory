import XuGap.AxialSlots

/-!
# The vector weight from the physical spin lift

The normalization of the axis is read on the undotted spinor,
before applying the axial field covariance. Its conjugate supplies
the other half of the vector weight.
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


variable {C} {p : Bool} {s f : V} {j : ℝ} {u v : WeylPair}
  {T : SpinFrame Z u v} {m n : ℕ}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}

def SpinFrame.spinAligned (T : SpinFrame Z u v) (B : SpinKinematics Z.action) :=
  ∀ E : GapScale, boostFactor E (1/2) • B.matrix (T.boost E).g u = v

theorem SpinFrame.spinAligned.scaled (a : T.spinAligned B) (c : ℂ) (E : GapScale) :
    boostFactor E (1/2) • B.matrix (T.boost E).g (c • u) = c • v := by
  rw [map_smul,smul_comm,a E]

theorem MultipletChart.axialCovariance.scaled (h : C.axialCovariance B)
    {w y : WeylPair} {E : ℝ} {g : Λ}
    (e : boostFactor E (1/2) • B.matrix g w = y) :
    PointTurn C g (boostFactor E 1) (F.axialState (w,conj w)) (F.axialState (y,conj y)) := by
  have h₁ : conj y = boostFactor E (1/2) • dottedMap (B.matrix g) (conj w) := by
    rw [← e]
    ext i
    simp [dottedMap,boostFactor_conj]
  have h₂ : F.axialState (y,conj y) =
      boostFactor E 1 • F.axialState (B.row g (w,conj w)) := by
    rw [h₁]
    rw [← e]
    simp only [PointMultiplet.axialState,SpinKinematics.row,map_smul,
      LinearMap.smul_apply,smul_smul,← boostFactor_add,
      show (1:ℝ)/2+1/2 = 1 by norm_num]
  intro x r
  rw [h₂,C.point_scale,← h g (w,conj w) x r]

theorem MultipletChart.axialCovariance.orbit (h : C.axialCovariance B)
    (p : ∀ i k, C.HasParity false (F.J i k))
    (a : ∀ u, spinRay u 0 = 1 → ∃ v, ∃ T : SpinFrame Z u v, T.spinAligned B) :
    C.EvenOrbit 1 F.axialTable := by
  intro z
  let c := (Real.sqrt (nullChart z 0))⁻¹
  have t := (nullChart_future z).1
  have g : spinRay ((c:ℂ) • spinLine z) = unitNull z := by
    rw [spinRay_scale,spinRay_line,show c^2 = (nullChart z 0)⁻¹ by
      unfold c; rw [inv_pow,Real.sq_sqrt t.le]]
    rfl
  obtain ⟨v,T,hT⟩ := a ((c:ℂ) • spinLine z) (by rw [g,unitNull_time])
  let y := (c:ℂ)⁻¹ • v
  refine ⟨_,v,T,F.axialState (y,conj y),g,MultipletChart.axialState_parity p _,?_⟩
  rw [F.axialTable_ray]
  intro E
  have b := hT.scaled (c:ℂ)⁻¹ E
  rw [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (by unfold c; positivity : c ≠ 0))] at b
  exact h.scaled b

#print axioms XuGap.SpinFrame.spinAligned.scaled
#print axioms XuGap.MultipletChart.axialCovariance.scaled
#print axioms XuGap.MultipletChart.axialCovariance.orbit

end XuGap
