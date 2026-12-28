import SpacelikeBox
import LocalBounds.Common
import XuGap.RecoverCentered

/-!
# Centered translates in the physical energy band

The vacuum hull only needs translation invariance and uniqueness
on the full Hilbert space. Both are consequences of the given
generators and the vacuum line of the smooth sector.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose
variable {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : Fields m t Λ} {A : Ops D} (g : Generators m)

def vacuumMotion (g : Generators m) : VacuumTranslations H where
  U x := m.U (-(coordinates x))
  vac := (s.Ω:H)
  mul x y v := by rw [map_add,neg_add,m.add]; rfl
  isometry x v := m.unit_norm _ _
  invariant x v := by
    rw [← ContinuousLinearMap.adjoint_inner_left,m.unitary,ground_fixed g]
  unique v h k := by
    obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp (invariant_unique g v
      (fun x => by
        simpa only [ContinuousLinearEquiv.apply_symm_apply,neg_neg] using k (coordinates.symm (-x))))
    rw [← hz,inner_smul_right,inner_self_eq_norm_sq_to_K,
      show ‖(s.Ω:H)‖ = 1 from s.unit] at h
    simp at h
    rw [← hz,h,zero_smul]

theorem cut_shift (m : Motion s) (he : 0 < e) (x : Spacetime) (A : Ops D) :
    cutAt s e (shifted m x A) = (m.tr e).orbit (cutAt s e A) x := by
  ext w
  apply ext_inner_left ℂ
  intro v
  have h (u v : H) (B : Ops D) :
      ⟪u,cutAt s e B v⟫_ℂ = ⟪s.cut.core he.le u,B.act (s.cut.core he.le v)⟫_ℂ := by
    rw [cutAt,dif_pos he]
    change ⟪u,s.P e (s.right he.le B v)⟫_ℂ = _
    rw [← s.cut.hermitian e he.le]
    rfl
  rw [h,shifted_form,Translations.orbit,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,← ContinuousLinearMap.adjoint_inner_left,h]
  rw [show s.cut.core he.le (ContinuousLinearMap.adjoint ((m.tr e).L x) v) =
    m.move x (s.cut.core he.le v) from Subtype.ext (m.left e he x v),
    show s.cut.core he.le ((m.tr e).R x w) = m.move x (s.cut.core he.le w) from
      Subtype.ext (m.right e he x w)]

include g in
theorem vac_shift (x : Spacetime) (A : Ops D) :
    ((shifted m x A).act s.Ω : H) = m.U (-x) (A.act s.Ω) := by
  change m.U (-x) (A.act (m.move x s.Ω)) = _
  rw [show m.move x s.Ω = s.Ω from Subtype.ext (ground_fixed g x)]

theorem shift_shift (m : Motion s) (x y : Spacetime) (A : Ops D) :
    shifted m x (shifted m y A) = shifted m (x+y) A := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change m.U (-x) (m.U (-y) (A.act (m.move y (m.move x v)))) =
    m.U (-(x+y)) (A.act (m.move (x+y) v))
  have h : m.move y (m.move x v) = m.move (x+y) v := by
    rw [add_comm]
    exact Subtype.ext (DFunLike.congr_fun (m.add y x) (v:H)).symm
  rw [h,neg_add,m.add]
  rfl

#print axioms XuGap.EnergyUnits.cut_shift
#print axioms XuGap.EnergyUnits.vac_shift
#print axioms XuGap.EnergyUnits.shift_shift
end EnergyUnits
end XuGap
