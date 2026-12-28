import XuGap.BoundedConstant
import XuGap.AverageLocal

/-!
# Vacuum subtraction for measurements on the physical sector

The translations are rescaled on the entire Hilbert space.
The same dense pool of local preparations works at every radius,
and every fixed member is eventually spacelike to the translated
support, uniformly on each compact set.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

open Metric ContinuousLinearMap
variable {r : ℝ} (hr : 0 < r)

def VacuumTranslations.inUnits (T : VacuumTranslations H) (hr : 0 < r) :
    VacuumTranslations H where
  U x := T.U (r • x)
  vac := T.vac
  mul x y v := by rw [T.mul,smul_add]
  isometry _ := T.isometry _
  invariant _ := T.invariant _
  unique v h k := T.unique v h (fun x => by simpa [smul_inv_smul₀ hr.ne'] using k (r⁻¹ • x))

def subtractMean (Ω : H) (A : H →L[ℂ] H) := A - ⟪Ω,A Ω⟫_ℂ • (1 : H →L[ℂ] H)

variable (A : H →L[ℂ] H)

theorem ContinuumSector.move_vac (x : Momentum) :
    S.move x X.fields.vacuum = X.fields.vacuum := S.fixed_of_ground X.ground _

theorem ContinuumSector.mean_fixed (x : Momentum) :
    ⟪(X.fields.vacuum:H),S.transport x A X.fields.vacuum⟫_ℂ =
      ⟪(X.fields.vacuum:H),A X.fields.vacuum⟫_ℂ := by
  rw [S.transport_inner,X.move_vac]

theorem ContinuumSector.mean_zero :
    ⟪(X.fields.vacuum:H),subtractMean (X.fields.vacuum:H) A X.fields.vacuum⟫_ℂ = 0 := by
  simp [subtractMean,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    X.fields.normalized]

theorem ContinuumSector.cov_vac (x y : Momentum) :
    S.transport (r • (x+y)) A X.fields.vacuum =
      S.move (r • x) (S.transport (r • y) A X.fields.vacuum) := by
  rw [smul_add,S.transport_add,S.transport_apply,mul_apply,mul_apply,X.move_vac]

theorem ContinuumSector.local_center {O : Set Momentum} (h : EvenAt X.fields O A) :
    EvenAt X.fields O (subtractMean (X.fields.vacuum:H) A) := by
  intro p hp v
  simp only [subtractMean,sub_apply,smul_apply,one_apply,h p hp,map_sub,map_smul]

def JointSpectrum.globalOrbit (S : JointSpectrum H) (r : ℝ) (A : H →L[ℂ] H) :
    BoundedOrbit (fun x => S.transport (r • x) A) where
  strong v := (S.transport_cont A v).comp (continuous_const.smul continuous_id)
  cost := ‖A‖
  bound _ := S.transport_bound _ _

def ContinuumSector.prepare (l : OperatorLocality X.fields)
    (h : EvenAt X.fields (closedBall 0 (2*r)) A) :
    Prepared (X.translations.inUnits hr)
      (fun x => S.transport (r • x) (subtractMean (X.fields.vacuum:H) A)) where
  orbit := S.globalOrbit _ _
  center x := (X.mean_fixed _ (r • x)).trans (X.mean_zero A)
  cov := X.cov_vac _
  pool := X.fields.boundedPool
  total := X.fields.pool_dense X.cyclic
  far W hw K hk := by
    obtain ⟨V,hv,hW⟩ := hw
    filter_upwards [apart_ray hr hk hv] with j hj
    intro x hx
    apply l.commute (hj x hx) _ hW
    rw [← shift_ball]
    exact X.even_shift _ ((X.local_center A h).mono
      (closedBall_subset_closedBall (by linarith : 2*r ≤ 4*r)))

omit [CompleteSpace H] in
theorem JointSpectrum.centered_cut (S : JointSpectrum H) (E : ℝ) (Ω : H) :
    compressed (S.cut E) (subtractMean Ω A) = centeredOp (S.cut E) Ω A := by
  change S.cut E * (A - _ • (1 : H →L[ℂ] H)) * S.cut E = _ - _ • S.cut E
  rw [mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,S.nested le_rfl]
  rfl

#print axioms XuGap.ContinuumSector.move_vac
#print axioms XuGap.ContinuumSector.mean_fixed
#print axioms XuGap.ContinuumSector.mean_zero
#print axioms XuGap.ContinuumSector.cov_vac
#print axioms XuGap.ContinuumSector.local_center
#print axioms XuGap.JointSpectrum.centered_cut

end XuGap
