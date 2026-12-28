import LocalBounds.UnitSector
import LocalBounds.LinePoly

/-!
# Spacetime and infinitesimal generators in the rescaled sector

Only the argument of the original translation is changed. The bounded
extensions at a scaled cutoff e are the given extensions at e/r.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4700

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
local notation "OpH" => H →L[ℂ] H

def Compose.unitTranslations (U : Translations H) (r : ℝ) : Translations H where
  L x := U.L (r • x)
  R x := U.R (r • x)
  l0 := by rw [smul_zero,U.l0]
  r0 := by rw [smul_zero,U.r0]
  mulL x y := by rw [smul_add,U.mulL]
  mulR x y := by rw [smul_add,U.mulR]
  diffL := U.diffL.comp ((differentiable_const r).smul differentiable_id)
  diffR := U.diffR.comp ((differentiable_const r).smul differentiable_id)
  normL _ := U.normL _
  normR _ := U.normR _

def Compose.unitMotion (m : Motion s) (hr : 0 < r) : Motion (unitSector s hr) where
  U x := m.U (r • x)
  zero := by rw [smul_zero,m.zero]
  add x y := by rw [smul_add,m.add]
  unitary x := by rw [smul_neg,m.unitary]
  strong v := (m.strong v).comp (continuous_const.smul continuous_id)
  domain _ := m.domain _
  tr e := unitTranslations (m.tr (e/r)) r
  right e he x v := m.right _ (div_pos he hr) (r • x) v
  left e he x v := m.left _ (div_pos he hr) (r • x) v

theorem Compose.unit_orbit (m : Motion s) (hr : 0 < r) (e : ℝ)
    (A : OpH) (x : Spacetime) :
    ((unitMotion m hr).tr e).orbit A x = (m.tr (e/r)).orbit A (r • x) := rfl

theorem Compose.unit_generator_block (s : Sector D) (hr : 0 < r)
    (he : 0 ≤ e) (A : Ops D) :
    (unitSector s hr).right he ((r:ℂ) • A) =
      (r:ℂ) • s.right (div_nonneg he hr.le) A := by
  ext v
  rfl

def Compose.unitGenerators (g : Generators m) (hr : 0 < r) :
    Generators (unitMotion m hr) where
  π i := (r:ℂ) • g.π i
  time := by rw [g.time]; rfl
  hermitian i := by rw [ops_dagger_smul,g.hermitian,Complex.conj_ofReal]
  reduce d hd i u := by
    change s.P (d/r) ((r:ℂ) • ((g.π i).act u : H)) = _
    rw [map_smul,g.reduce _ (div_pos hd hr)]
    rfl
  cone d hd i := by
    rw [unit_generator_block,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (g.cone _ (div_pos hd hr) i) hr.le).trans_eq
      (mul_div_cancel₀ _ hr.ne')
  left d hd i := by
    have h := (g.scaled (div_pos hd hr) i r 0).1
    rw [unit_generator_block,smul_smul]
    simpa only [smul_zero,Translations.l0,mul_one,Generators.omega,
      dif_pos (div_pos hd hr)] using h
  right d hd i := by
    have h := (g.scaled (div_pos hd hr) i r 0).2
    rw [unit_generator_block,smul_smul,neg_mul]
    simpa only [smul_zero,Translations.r0,one_mul,Generators.omega,
      dif_pos (div_pos hd hr)] using h

#print axioms XuGap.Compose.unit_orbit
#print axioms XuGap.Compose.unit_generator_block
end XuGap
