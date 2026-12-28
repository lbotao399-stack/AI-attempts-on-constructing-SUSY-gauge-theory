import XuGap.DottedOddBound

/-!
# The rotation shell and dotted primitive come from the same point fields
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

def SpinMultiplet.rotationFields (A : SpinMultiplet C B R) (hu : spinRay u 0 = 1) :
    RotationFields V :=
  (A.curl hu).fields (spinPartner_det (spinRay_conj_one u hu)) C.anomaly_nonzero

theorem SpinMultiplet.rotation_slot :
    RotationSlot F (A.rotationFields hu) u (spinPartner (conj u)) :=
  ⟨rfl,fun _ => rfl⟩

theorem SpinMultiplet.rotation_curl :
    (A.rotationFields hu).B = (-2 * F.cX) • R (dottedQuartic u) := rfl

variable (B) in
theorem SpinKinematics.reverse_columns :
    dottedMap (B.matrix (B.rotateTo hu)⁻¹) (spinUnit 0) = conj u ∧
    dottedMap (B.matrix (B.rotateTo hu)⁻¹) (spinUnit 1) = spinPartner (conj u) := by
  rw [dottedMap_unit,dottedMap_unit,spinPartner_conj,← B.rotated_first hu,← B.rotated_second hu,
    B.action_cancel,B.action_cancel]
  exact ⟨rfl,rfl⟩

/-- The reference decomposition uses one spin action. The last condition asks
for the actual middle slot only on the primitive of the scalar relation. -/
structure DottedDecomposition (A : SpinMultiplet C B R)
    (S : DottedSpin V WeylPair) (v : V) : Prop where
  charge : S.q = F.bar 1
  scalar : ∀ g, A.act g (S.q v) = S.q v
  casimir : ∀ g w, S.casimir (A.act g w) = A.act g (S.casimir w)
  first : ∀ w, S.first w = S.fundamental w (spinUnit 0)
  spin : ∀ g w z, A.act g (S.fundamental w z) =
    S.fundamental w (dottedMap (B.matrix g) z)
  tensors : ∀ k, ∃ D : SpinSlots 1 (2*k+4) →ₗ[ℂ] V,
    A.dottedTensor (n := 2*k+3) D ∧ S.component k v = D (middleSlot k)

variable {S : DottedSpin V WeylPair} {v : V} (b : DottedDecomposition A S v)

def DottedDecomposition.frame (b : DottedDecomposition A S v) (hu : spinRay u 0 = 1) :
    DottedFrame S (conj u) (A.rotationFields hu).q where
  act := A.act (B.rotateTo hu)⁻¹
  rotate w := by
    have h := A.right (B.rotateTo hu)⁻¹ (spinUnit 1) w
    rw [HookFrame.q,show spinEval (spinUnit 1) F.rightHook.bar = F.bar 1 from
      spinColumn_unit F.bar 1,(B.reverse_columns hu).2] at h
    rw [b.charge]
    exact h.symm
  commute := b.casimir _
  column w := by rw [b.first,b.spin,(B.reverse_columns hu).1]

include b in
theorem DottedDecomposition.invariant {w : V} (h : w = S.q v) :
    (b.frame A hu).act w = w := by
  rw [h]
  exact b.scalar _

include b in
theorem DottedDecomposition.high (d : B.chargeLaw) (o : A.oddStatistics) (k : ℕ) :
    C.dottedTerm k ((b.frame A hu).act (S.component k v)) := by
  obtain ⟨L,a,h⟩ := b.tensors k
  rw [h]
  exact A.dotted_high d o a (B.rotateTo hu)⁻¹

#print axioms XuGap.SpinMultiplet.rotation_slot
#print axioms XuGap.SpinMultiplet.rotation_curl
#print axioms XuGap.SpinKinematics.reverse_columns
#print axioms XuGap.DottedDecomposition.invariant
#print axioms XuGap.DottedDecomposition.high

end XuGap
