import MpwClaim

/-!
# Bound every index, including the finitely many indices outside the asymptotic tail
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace MeanScaling

open LevelReadings
open SectorMoments (Width labels)
variable {n m k j : ℕ} {r : ℕ → ℝ} {f g : ℕ → ℂ} {δ : ℝ}

theorem power_add {x : ℝ} (p : 0 < x) (a b : ℝ) :
    power x (a+b) = power x a * power x b := by
  rw [power,power,power,Real.rpow_add p,Complex.ofReal_mul]

theorem power_norm {x : ℝ} (p : 0 < x) (a : ℝ) :
    ‖power x a‖ = x ^ a := by
  rw [power,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg p.le _)]

theorem tend_power (hr : Tendsto r atTop (𝓝 0)) (p : 0 < δ) :
    Tendsto (fun q => (r q) ^ δ) atTop (𝓝 0) := by
  have e := (Real.continuousAt_rpow_const 0 δ (.inr p.le)).tendsto.comp hr
  simpa only [Real.zero_rpow p.ne'] using e

theorem slow_iff : SlowClaim := by
  intro r p h f
  constructor
  · intro a ε he
    obtain ⟨C,k⟩ := (a ε he).norm.bddAbove_range
    refine ⟨C,fun q => ?_⟩
    have e := k (mem_range_self q)
    rw [norm_mul,power_norm (p q)] at e
    rw [Real.rpow_neg (p q).le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos (p q) _),mul_comm]
    exact e
  intro b ε he
  have hp := half_pos he
  obtain ⟨C,t⟩ := b _ hp
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have z := (tend_power h hp).const_mul C
  rw [mul_zero] at z
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) z
  rw [norm_mul,power_norm (p q)]
  refine (mul_le_mul_of_nonneg_left (t q) (Real.rpow_nonneg (p q).le ε)).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add (p q),show ε + -(ε/2) = ε/2 by ring]

#print axioms MeanScaling.power_add
#print axioms MeanScaling.power_norm
#print axioms MeanScaling.tend_power
#print axioms MeanScaling.slow_iff
end MeanScaling
