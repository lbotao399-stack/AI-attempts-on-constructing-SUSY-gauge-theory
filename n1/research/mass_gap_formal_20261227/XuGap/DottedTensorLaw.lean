import XuGap.DottedSlotWeights

/-!
# From the polarized tensor law to every slot, including the middle weight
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

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {u : WeylPair} (hu : spinRay u 0 = 1)

variable {n : ℕ} {D : SpinSlots 1 (n+1) →ₗ[ℂ] V}

def SpinMultiplet.dottedTensor (A : SpinMultiplet C B R)
    (D : SpinSlots 1 (n+1) →ₗ[ℂ] V) : Prop :=
  ∀ g y, A.act g (D (dottedPower n y)) = D (dottedPower n (dottedMap (B.matrix g) y))

variable (d : A.dottedTensor D)

theorem dotted_span (n : ℕ) (X : SpinSlots 1 (n+1)) :
    ∃ (z : Fin (1*(n+1)) → WeylPair) (c : Fin (1*(n+1)) → ℂ),
      X = ∑ i, c i • dottedPower n (z i) := by
  obtain ⟨y,_,h⟩ := extremal_finite 1 (n+1) isOpen_univ univ_nonempty
  obtain ⟨c,e⟩ := h X
  refine ⟨fun i => conj (spinLine (y i)),c,?_⟩
  simp only [dottedPower_line,e]

include d in
theorem SpinMultiplet.dottedTensor.range (g : Λ) {v : V} (h : v ∈ LinearMap.range D) :
    A.act g v ∈ LinearMap.range D := by
  obtain ⟨X,rfl⟩ := h
  obtain ⟨z,c,e⟩ := dotted_span n X
  refine ⟨∑ i, c i • dottedPower n (dottedMap (B.matrix g) (z i)),?_⟩
  simp only [e,map_sum,map_smul,d _ _]

include d in
theorem SpinMultiplet.dottedTensor.slots (t : ℝ) (X : SpinSlots 1 (n+1)) :
    A.act (B.longitudinal t)⁻¹ (D X) = D (weightSlots n t X) := by
  obtain ⟨z,c,e⟩ := dotted_span n X
  simp only [e,map_sum,map_smul,d _ _,B.inverse_power]

include d in
theorem SpinMultiplet.dottedTensor.central (X : SpinSlots 1 (n+1)) :
    A.act B.central (D X) = (-1:ℂ)^n • D X := by
  obtain ⟨z,c,e⟩ := dotted_span n X
  have r (y : WeylPair) : dottedMap (B.matrix B.central) y = (-1:ℂ) • y := by
    simp [dottedMap,B.central_matrix]
  simp only [e,map_sum,map_smul,d _ _,r,dottedPower_scale,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

def middleSlot (k : ℕ) : SpinSlots 1 (2*k+4) :=
  Pi.single (0,⟨k+1,by omega⟩) 1

theorem weightSlots_middle (k : ℕ) (t : ℝ) :
    weightSlots (2*k+3) t (middleSlot k) = (Real.exp (t*(1/2)) : ℂ) • middleSlot k := by
  funext i
  rw [weightSlots_apply,Pi.smul_apply,smul_eq_mul]
  by_cases h : i = (0,⟨k+1,by omega⟩)
  · subst i
    have e : dottedWeight (2*k+3) ⟨k+1,by omega⟩ = 1/2 := by
      unfold dottedWeight
      push_cast
      ring
    rw [e]
  simp [middleSlot,Pi.single_apply,h]

theorem SpinMultiplet.middle_weight {k : ℕ} {L : SpinSlots 1 (2*k+4) →ₗ[ℂ] V}
    (d : A.dottedTensor (n := 2*k+3) L) (t : ℝ) :
    A.act (B.longitudinal t)⁻¹ (L (middleSlot k)) =
      (Real.exp (t*(1/2)) : ℂ) • L (middleSlot k) := by
  rw [d.slots,weightSlots_middle,map_smul]

#print axioms XuGap.dotted_span
#print axioms XuGap.SpinMultiplet.dottedTensor.range
#print axioms XuGap.SpinMultiplet.dottedTensor.slots
#print axioms XuGap.SpinMultiplet.dottedTensor.central
#print axioms XuGap.weightSlots_middle
#print axioms XuGap.SpinMultiplet.middle_weight

end XuGap
