import CommonRing.ChiralPoint
import CommonRing.PositiveTime

/-! Actual point forms with arbitrary positive Euclidean time on either side. -/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2400000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {r t : ℝ}

def heatForm (A : PointForm J.resolution.pieces) (hr : 0 < r) : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂ (((A.read 0).comp (smoothed J hr)).compl₂ (smoothed J hr))
    (4 * A.C * (Real.exp r * (A.m+2).factorial / r^(A.m+2))^2) (by
      intro u v
      have hc := A.nonneg
      refine (A.bound _ _ _).trans ((mul_le_mul
        (mul_le_mul_of_nonneg_left (smooth_cost J hr _ _) (by positivity))
        (smooth_cost J hr _ _) (apply_nonneg _ _) (by positivity)).trans_eq ?_)
      ring)

def heatInsert (A : PointForm J.resolution.pieces) (hr : 0 < r) : H →L[ℂ] H :=
  ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin (heatForm A hr))

theorem heat_entry (A : PointForm J.resolution.pieces) (hr : 0 < r) (u v : H) :
    ⟪u,heatInsert A hr v⟫_ℂ = A.read 0 (smoothed J hr u) (smoothed J hr v) := by
  rw [heatInsert,ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F) {s : V} (sc : PointScalar F s)
local notation "Ω" => Z.fields.vacuum
local notation "A" => Z.fields.form (C.label false s)

theorem smooth_vacuum (Z : ContinuumSector J Λ ι) (hr : 0 < r) :
    smoothed J hr (Z.fields.vacuum:H) = Z.fields.vacuum := by
  apply Subtype.ext
  change J.read (heat r) _ = _
  rw [vacuum_symbol Z (heat_bounded hr.le),heat_zero,one_smul]

include sc in
theorem chiral_heat (hr : 0 < r) (ht : 0 < t) (x : Spatial) :
    ⟪(Ω:H),heatInsert A hr (J.U (0,x) (heatInsert A ht Ω))⟫_ℂ = (C.mean s)^2 := by
  rw [heat_entry,smooth_vacuum Z hr]
  apply chiral_origin_pair C sc (fun u => smoothed J hr (J.U (0,x) u)) (smoothed J ht)
    ((heat_bounded hr.le).product (translationWave_bounded (0,x))) (heat_bounded ht.le)
    (by simp [heat_zero,translationWave,timePhase]) (heat_zero t)
  · intro u
    rw [J.mul (heat_bounded hr.le) (translationWave_bounded (0,x))]
    rfl
  · intro u
    rfl
  · intro u
    rw [heat_entry,smooth_vacuum Z ht]

#print axioms XuGap.NativeSchwartz.heatForm
#print axioms XuGap.NativeSchwartz.heatInsert
#print axioms XuGap.NativeSchwartz.heat_entry
#print axioms XuGap.NativeSchwartz.smooth_vacuum
#print axioms XuGap.NativeSchwartz.chiral_heat
end XuGap.NativeSchwartz
