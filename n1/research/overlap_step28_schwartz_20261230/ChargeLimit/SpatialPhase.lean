import ChargeLimit.FlowDualCone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The ordinary spatial phase at positive heat and the exact
finite-difference bound forced by the closed light cone. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : Rep E} {φ : R.Character} {p : Fin 4 → ℝ} {z : Four}

open Physical Tubes

def spacePair (p : Fin 4 → ℝ) (a : Three) := lorentzForm p (point a.ofLp)

lemma spatial_coord (a : Three) : spacePart (point a.ofLp) = a := by
  ext i
  exact point_space _ i

lemma pair_inner (p : Fin 4 → ℝ) (a : Three) :
    spacePair p a = -⟪a,spacePart (WithLp.toLp 2 p)⟫_ℝ := by
  rw [spacePair,pairing_formula,spatial_coord,point_time,zero_mul,zero_sub]

lemma pair_bound (hp : cone p) (a : Three) : |spacePair p a| ≤ ‖a‖ * p 3 := by
  have hq : weakFuture (WithLp.toLp 2 p) := hp
  rw [pair_inner,abs_neg]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hq.bound (norm_nonneg _))

lemma pair_scale (p : Fin 4 → ℝ) (a : Three) (t : ℝ) :
    spacePair p (t • a) = t * spacePair p a := by
  rw [pair_inner,pair_inner,real_inner_smul_left,mul_neg]

def spatialPhase (p : Fin 4 → ℝ) (t : ℝ) (a : Three) : ℂ :=
  (Real.exp (-(t * p 3)) : ℂ) * exp (I * spacePair p a)

lemma phase_eq (p : Fin 4 → ℝ) (t : ℝ) (a : Three) :
    heatSymbol (tick t + locate a) (freq p) = spatialPhase p t a := by
  change heatSymbol (tick t + coord (point a.ofLp)) (freq p) = _
  rw [heatSymbol,oscillation_add,oscillation_tick,oscillation_coord,exp_add,
    spatialPhase,ofReal_exp,ofReal_neg,ofReal_mul]
  rfl

lemma spatialPhase_zero (p : Fin 4 → ℝ) (t : ℝ) :
    spatialPhase p t 0 = (Real.exp (-(t * p 3)) : ℂ) := by
  simp [spatialPhase,pair_inner]

lemma phase_difference (hp : cone p) {t : ℝ} {a : Three} (ha : ‖a‖ ≤ t) :
    ‖spatialPhase p t a - spatialPhase p t 0‖ ≤ ‖1 - spatialPhase p t 0‖ := by
  have ht := (norm_nonneg a).trans ha
  have hb := (pair_bound hp a).trans (mul_le_mul_of_nonneg_right ha hp.1)
  have he := Real.exp_pos (-(t * p 3))
  have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hp.1))
  have hd : Real.exp (-(t * p 3)) * (t * p 3 + 1) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) he.le).trans_eq ?_
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  rw [spatialPhase_zero,spatialPhase,← mul_sub_one,norm_mul,norm_real,Real.norm_eq_abs,
    abs_of_pos he,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hh)]
  refine (mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le he.le).trans ?_
  rw [Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hb he.le).trans (by linarith)

end ChargeLimit.Heat
