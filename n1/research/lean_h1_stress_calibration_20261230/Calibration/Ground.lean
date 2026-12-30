import Calibration.Tensor

/-! If a compact field commutes with the time generator it is scalar. Only the original joint spectrum, vacuum uniqueness and separation of the local polynomial algebra enter. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.Calibration

set_option maxHeartbeats 600000

open XuGap.VacuumStress
open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}

theorem projection (Z : ContinuumSector J Λ ι) (u : J.resolution.smooth)
    (hu : Z.fields.susy.P 0 u = 0) :
    J.cut 0 u = (u : H) := by
  apply Z.energy.right 0 le_rfl
  intro d hd
  have h := Z.energy.high d hd.le u
  rw [hu,Submodule.coe_zero,map_zero,sub_zero,norm_zero] at h
  by_contra hn
  exact (not_lt_of_ge h) (mul_pos hd (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))))

theorem scalar_on_vacuum (Z : ContinuumSector J Λ ι) (u : J.resolution.smooth)
    (hu : Z.fields.susy.P 0 u = 0) :
    u = ⟪(Z.fields.vacuum : H),(u : H)⟫_ℂ • Z.fields.vacuum := by
  apply Subtype.ext
  exact (projection Z u hu).symm.trans
    (J.vacuum_projection _ Z.fields.normalized Z.ground Z.unique _)

theorem scalar_of_energy (Z : ContinuumSector J Λ ι) (a : ι) {g : SpaceTest}
    (hg : HasCompactSupport ⇑g)
    (h : Commute (Z.fields.susy.P 0) (Z.fields.smear a g).act) :
    ∃ z : ℂ, (Z.fields.smear a g).act = z • (1 : Module.End ℂ J.resolution.smooth) := by
  let A := (Z.fields.smear a g).act
  have hc : Z.fields.susy.P 0 (A Z.fields.vacuum) = 0 := by
    change (Z.fields.susy.P 0 * A) Z.fields.vacuum = 0
    rw [show Z.fields.susy.P 0 * A = A * Z.fields.susy.P 0 from h.eq,Module.End.mul_apply,
      Z.ground_energy,map_zero]
  have hi : (1 : Module.End ℂ J.resolution.smooth) ∈ polynomials Z.fields :=
    Submodule.subset_span (show ∃ p, LocalPolynomial Z.fields univ p 1 from ⟨_,.unit⟩)
  refine ⟨⟪(Z.fields.vacuum : H),(A Z.fields.vacuum : H)⟫_ℂ,
    (polynomial_ext (smear_polynomial Z a hg) ((polynomials Z.fields).smul_mem _ hi)).mpr ?_⟩
  exact scalar_on_vacuum Z _ hc

#print axioms XuGap.Calibration.projection
#print axioms XuGap.Calibration.scalar_on_vacuum
#print axioms XuGap.Calibration.scalar_of_energy

end XuGap.Calibration
