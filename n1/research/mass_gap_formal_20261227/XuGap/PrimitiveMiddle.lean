import XuGap.PolarizedCollision

/-!
# The reference primitive has weight one half and is odd in the same representation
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

variable {S : DottedSpin V WeylPair} {v : V} (b : DottedDecomposition A S v)

include b in
theorem DottedDecomposition.source_weight (t : ℝ) :
    A.act (B.longitudinal t)⁻¹ (S.source v) =
      (Real.exp (t*(1/2)) : ℂ) • S.source v := by
  obtain ⟨s,e⟩ := S.finite v
  have r : A.act (B.longitudinal t)⁻¹ (S.first v) =
      (Real.exp (t*(1/2)) : ℂ) • S.first v := by
    rw [b.first,b.spin,dottedMap_unit,B.inverse_column,conj_real_smul,spinUnit_real,
      show entryWeight 0 = 1/2 by simp [entryWeight],map_smul]
  rw [e,map_add,map_sum,r,smul_add,Finset.smul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  obtain ⟨D,d,w⟩ := b.tensors i
  rw [w,A.middle_weight d]

include b in
theorem DottedDecomposition.source_odd :
    A.act B.central (S.source v) = -S.source v := by
  obtain ⟨s,e⟩ := S.finite v
  have r : A.act B.central (S.first v) = -S.first v := by
    rw [b.first,b.spin,B.central_matrix]
    simp [dottedMap]
  rw [e,map_add,map_sum,r,neg_add,← Finset.sum_neg_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  obtain ⟨D,d,w⟩ := b.tensors i
  have a : Odd (2*i+3) := ⟨i+1,by omega⟩
  rw [w,d.central,a.neg_one_pow,neg_one_smul]

variable (p : A.tensorFields)

theorem DottedDecomposition.frame_weight :
    (A.pointBoost hu (A.rotation_slot hu) p).Weight (1/2) ((b.frame A hu).Y v) := by
  intro t
  change A.act (B.labBoost hu t) (A.act (B.rotateTo hu)⁻¹ (S.source v)) =
    (Real.exp (t*(1/2)) : ℂ) • A.act (B.rotateTo hu)⁻¹ (S.source v)
  rw [← Module.End.mul_apply,← map_mul,SpinKinematics.labBoost,mul_inv_cancel_right,
    map_mul,Module.End.mul_apply,b.source_weight A,map_smul]

theorem DottedDecomposition.frame_odd :
    (A.pointBoost hu (A.rotation_slot hu) p).parity ((b.frame A hu).Y v) =
      -(b.frame A hu).Y v := by
  change A.act B.central (A.act (B.rotateTo hu)⁻¹ (S.source v)) =
    -(A.act (B.rotateTo hu)⁻¹ (S.source v))
  rw [← A.central_commute p,b.source_odd A,map_neg]

#print axioms XuGap.DottedDecomposition.source_weight
#print axioms XuGap.DottedDecomposition.source_odd
#print axioms XuGap.DottedDecomposition.frame_weight
#print axioms XuGap.DottedDecomposition.frame_odd

end XuGap
