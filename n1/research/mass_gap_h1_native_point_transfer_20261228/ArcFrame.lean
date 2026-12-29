import D4Bridge.ArcTensors

/-! A determinant-one dotted change of spin frame acts by one field equivalence on every tested multiplet. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {K : TensorBasis V} (D : TensorLaw P K)


include D in
theorem tensor_dotted_frame (Y : SpecialTensor R)
    (m : Module.End ℂ WeylPair) (hm : unitSpin m) :
    ∃ e : V ≃ₗ[ℂ] V, dottedOnly K m e.toLinearMap ∧
      (∀ i w, e (F.Q i w) = F.Q i (e w)) ∧
      (∀ z w, e (F.rightHook.q z w) = F.rightHook.q (m z) (e w)) ∧
      (∀ i d, e (F.rightHook.j i d) = F.rightHook.j i (m d)) ∧
      (∀ d, e (Y.table (dottedMonomial 4 d)) = Y.table (dottedMonomial 4 (m d))) ∧
      ∀ x, (∀ g, R.act g x = x) → e x = x := by
  obtain ⟨g,rfl⟩ := B.full m hm
  obtain ⟨e,h⟩ := dotted_equiv D (B.proper g) (B.proper g⁻¹)
    (by rw [← map_mul, mul_inv_cancel, map_one])
    (by rw [← map_mul, inv_mul_cancel, map_one])
  exact ⟨e,fieldArc.powers D h, h.left, h.right, h.axial, h.quartic Y, fun _ => h.scalar⟩

#print axioms XuGap.NativeSchwartz.tensor_dotted_frame
end XuGap.NativeSchwartz
