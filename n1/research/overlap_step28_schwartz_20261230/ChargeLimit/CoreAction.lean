import ChargeLimit.Wave
import ChargeLimit.Partial

/-! A common invariant dense differentiability domain suffices.
In particular the domain need not contain any spectral cutoffs. -/
noncomputable section
open Filter MeasureTheory Complex
open scoped Topology InnerProductSpace
namespace ChargeLimit.Spectral.Rep
open Physical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {R : Rep H}

structure Core (R : Rep H) (D : Submodule ℂ H) where
  dense : Dense (D : Set H)
  stable : ∀ (x : X) (v : D), R.U x v ∈ D
  P : Fin 4 → D →ₗ[ℂ] H
  diff : ∀ (μ : Fin 4) (v : D), HasDerivAt (fun t => R.U (axis μ t) v) (I • P μ v) 0

namespace Core
variable {D : Submodule ℂ H} (C : R.Core D)

def act (x : X) (v : D) : D := ⟨_,C.stable x v⟩

lemma move (x : X) (v : D) (μ : Fin 4) :
    C.P μ (C.act x v) = R.U x (C.P μ v) := by
  have he := ((R.op x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (C.diff μ v)
  have hf : (R.op x).restrictScalars ℝ ∘ (fun t => R.U (axis μ t) v) =
      (fun t => R.U (axis μ t) (C.act x v)) := by
    funext t
    change R.U x (R.U _ v) = R.U _ (R.U x v)
    rw [← R.add,add_comm,R.add]
  rw [hf] at he
  have ha := (C.diff μ (C.act x v)).unique he
  change I • C.P μ (C.act x v) = R.U x (I • C.P μ v) at ha
  rw [map_smul] at ha
  exact smul_right_injective _ I_ne_zero ha

def combine (q : Fin 4 → ℂ) : D →ₗ[ℂ] H := ∑ μ, q μ • C.P μ

lemma combine_apply (q : Fin 4 → ℂ) (v : D) :
    C.combine q v = ∑ μ, q μ • C.P μ v := by
  simp only [combine,LinearMap.sum_apply,LinearMap.smul_apply]

lemma move_sum (q : Fin 4 → ℂ) (x : X) (v : D) :
    C.combine q (C.act x v) = R.U x (C.combine q v) := by
  simp only [combine_apply,move,map_sum,map_smul]

variable [CompleteSpace H]

lemma smear_P {f : Test} (hf : HasCompactSupport (⇑f)) (μ : Fin 4) (v : D) :
    (R.B f μ).val v = R.smear f (C.P μ v) := by
  let L : Test →L[ℂ] H := ((ContinuousLinearMap.apply ℂ H (v:H)).comp
    R.algebra.toSubalgebra.toSubmodule.subtypeL).comp R.A
  have hd := shift_derivative L hf μ
  have he := ((R.smear f).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (C.diff μ v)
  have ht : (R.smear f).restrictScalars ℝ ∘ (fun t => R.U (axis μ t) v) =
      (fun t => L (forward f μ t)) := by
    funext t
    change (R.A f * R.unitary (axis μ t)).val v = (R.A (shiftBy (axis μ t) f)).val v
    rw [translate,mul_comm]
  rw [ht] at he
  have hp : -R.smear (partialTest f μ) v = R.smear f (I • C.P μ v) := hd.unique he
  rw [map_smul,neg_eq_iff_eq_neg] at hp
  change I • R.smear (partialTest f μ) v = _
  rw [hp,smul_neg,smul_smul,I_mul_I,neg_one_smul,neg_neg]

end Core
end ChargeLimit.Spectral.Rep
