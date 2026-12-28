import LocalBounds.CanonicalTranslation
import LocalBounds.PairedTests

/-!
Fourier testing and the two vacuum columns, including the conjugated
kernel on the adjoint side. A transfer orbit uses the negative-frequency
argument, and its action on the vacuum reverses that sign.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {e : ℝ}
local notation "Oph" => H →L[ℂ] H

theorem Compose.tr_left_star (g : Generators m) (he : 0 < e) (x : Spacetime) :
    star ((m.tr e).L x) = (m.tr e).R x := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    (cut_extensions g he x u).1,(cut_extensions g he x v).2,
    inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,
    ← ContinuousLinearMap.adjoint_inner_right,m.unitary,neg_neg,
    s.cut.hermitian e he.le,s.cut.hermitian e he.le,
    ← ContinuousLinearMap.mul_apply,(ambient_reduce m he.le x).eq]
  rfl

theorem Compose.tr_orbit_star (g : Generators m) (he : 0 < e) (x : Spacetime) (Y : Oph) :
    star ((m.tr e).orbit Y x) = (m.tr e).orbit (star Y) x := by
  have hr : star ((m.tr e).R x) = (m.tr e).L x := by rw [← tr_left_star g he,star_star]
  rw [Translations.orbit,Translations.orbit,star_mul,star_mul,hr,tr_left_star g he,mul_assoc]

theorem Compose.tr_orbit_vac (g : Generators m) (he : 0 < e) (x : Spacetime) (Y : Oph)
    (hY : s.P e (Y s.Ω) = Y s.Ω) :
    (m.tr e).orbit Y x s.Ω = m.U (-x) (Y s.Ω) := by
  have vr : (m.tr e).R x s.Ω = (s.Ω:H) := by
    rw [(cut_extensions g he x _).2,s.fix he.le,ground_fixed g,sub_self,zero_add]
  rw [Translations.orbit,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    vr,(cut_extensions g he x _).1,hY]
  abel

def Compose.columnTest (m : Motion s) (k : Momentum → ℂ) (v : H) : H :=
  ∫ x, k x • m.U (coordinates ((2 * Real.pi) • x)) v

theorem Compose.test_columns (g : Generators m) (he : 0 < e) (f : CompactTransfer) (Y : Oph)
    (hY : s.P e (Y s.Ω) = Y s.Ω) (hZ : s.P e (star Y s.Ω) = star Y s.Ω) :
    operatorTest m e f Y s.Ω = columnTest m (inverseKernel f.test) (Y s.Ω) ∧
    star (operatorTest m e f Y) s.Ω =
      columnTest m (fun x => conj (inverseKernel f.test x)) (star Y s.Ω) := by
  obtain ⟨_,h⟩ := (operatorOrbit m).raw_bound e Y
  have hi := offsetRead_integrable f _ 0 ((operatorOrbit m).raw_cont e Y) h
  change offsetRead ((operatorOrbit m).raw e Y) 0 f s.Ω = _ ∧ star (offsetRead ((operatorOrbit m).raw e Y) 0 f) s.Ω = _
  unfold offsetRead columnTest
  constructor
  · rw [ContinuousLinearMap.integral_apply hi]
    apply integral_congr_ae
    filter_upwards with x
    rw [ContinuousLinearMap.smul_apply,add_zero]
    change _ • (m.tr e).orbit Y (coordinates ((-(2*Real.pi)) • x)) s.Ω = _
    rw [tr_orbit_vac g he _ _ hY,neg_smul,map_neg,neg_neg]
  · change (realAdjoint (∫ x, inverseKernel f.test x • (operatorOrbit m).raw e Y
        ((-(2*Real.pi)) • x + 0))) s.Ω = _
    rw [← realAdjoint.integral_comp_comm hi,
        ContinuousLinearMap.integral_apply (realAdjoint.integrable_comp hi)]
    apply integral_congr_ae
    filter_upwards with x
    change star (inverseKernel f.test x • (operatorOrbit m).raw e Y
        ((-(2*Real.pi)) • x + 0)) s.Ω = _
    rw [star_smul,ContinuousLinearMap.smul_apply,add_zero]
    change _ • star ((m.tr e).orbit Y (coordinates ((-(2*Real.pi)) • x))) s.Ω = _
    rw [tr_orbit_star g he,tr_orbit_vac g he _ _ hZ,neg_smul,map_neg,neg_neg]
    rfl

#print axioms XuGap.Compose.tr_left_star
#print axioms XuGap.Compose.tr_orbit_star
#print axioms XuGap.Compose.tr_orbit_vac
#print axioms XuGap.Compose.test_columns
end XuGap
