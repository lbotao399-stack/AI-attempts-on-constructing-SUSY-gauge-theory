import Plateau

/-!
# Two-sided transfer at physical energy u/r

The scalar multiplier and the two external contractions act after
spatial smearing. The box widths are in units of the separation.
-/
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped SchwartzMap FourierTransform InnerProductSpace
namespace XuGap
namespace SpatialInsertion

set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4300

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H
variable {d : Spatial → Momentum} {F K C U u ρ j τ : ℝ}

omit [CompleteSpace H] in
theorem sandwich (B W : Op) (hb : ‖B‖ ≤ 1) (hw : ‖W‖ ≤ 1) :
    ‖ContinuousLinearMap.mulLeftRight ℂ (Op) B W‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro Y
  change ‖B * Y * W‖ ≤ _
  rw [one_mul]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hb)))

theorem contract {D : Spatial → (H →L[ℂ] H)} {h : Spatial → ℂ} (hi : Integrable h)
    (dc : Continuous D) (bd : ∀ y, ‖D y‖ ≤ C)
    {F : Spatial → (Op)} (push : (Op) →L[ℂ] (Op)) (hp : ‖push‖ ≤ 1)
    (hu : 0 < u) (cov : ∀ y, F y = (↑(u^j) : ℂ) • push (D y)) :
    ‖∫ y, h y • F y‖ ≤ u^j * ‖(∫ y, h y • D y : Op)‖ := by
  have hd := spatial_smear_integrable (A := D) hi dc bd
  simp_rw [cov,smul_comm _ (↑(u^j) : ℂ)]
  rw [integral_smul]
  simp_rw [← map_smul]
  rw [push.integral_comp_comm hd,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ u^j)]
  exact mul_le_mul_of_nonneg_left
    ((push.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)) (by positivity)

theorem fits (f : CompactTransfer) (hu : u ∈ Ioc (0:ℝ) 1) (ht : 0 < τ)
    (phase : ∀ k, f.f k ≠ 0 → ∃ q : Momentum, ‖q‖ ≤ τ ∧
      ∀ y, offsetPhase (d y) k = spatialPhase (boostSpace u q) y)
    (k : Momentum) (hk : f.f k ≠ 0) :
    (∫ y, boxKernel spatialKernel (boostWidths u τ) 0 y * offsetPhase (d y) k) = 1 := by
  obtain ⟨q,hq,ident⟩ := phase k hk
  have hb := boost_widths_pos hu.1 ht
  simp_rw [ident]
  rw [boxKernel_phase hb,boxFrequency_plateau hb]
  intro i
  rw [PiLp.zero_apply,sub_zero]
  exact boost_box hu.1 hu.2 hq i

theorem box {A : Momentum → (H →L[ℂ] H)} {D : Spatial → (H →L[ℂ] H)}
    (f : CompactTransfer) (hu : u ∈ Ioc (0:ℝ) 1) (ht : 0 < τ)
    (cd : Continuous d)
    (phase : ∀ k, f.f k ≠ 0 → ∃ q : Momentum, ‖q‖ ≤ τ ∧
      ∀ y, offsetPhase (d y) k = spatialPhase (boostSpace u q) y)
    (ca : Continuous A) (ba : ∀ z, ‖A z‖ ≤ U) (dc : Continuous D) (bd : ∀ y, ‖D y‖ ≤ C)
    (cov : ∀ z, ∃ push : (Op) →L[ℂ] (Op), ‖push‖ ≤ 1 ∧
      ∀ y, A (z + d y) = (↑(u^j) : ℂ) • push (D y))
    (smear : ∀ b : Fin 3 → ℝ, (∀ i, 0 < b i) →
      ‖∫ y, boxKernel spatialKernel b 0 y • D y‖ ≤ F * √(b 0 * b 1 * b 2)) :
    ‖offsetRead A 0 f‖ ≤ (∫ x, ‖inverseKernel f.test x‖) *
      (F * (u^(j+1) * (τ/u)^((3:ℝ)/2))) := by
  have hb := boost_widths_pos hu.1 ht
  have hi := (boxKernel_integrable spatialKernel hb 0).1
  refine bound (A := A) f (boxKernel_cont spatialKernel (boostWidths u τ) 0) hi cd (fits f hu ht phase) ca ba ?_
  intro z
  obtain ⟨push,hp',hz⟩ := cov z
  refine (contract hi dc bd push hp' hu.1 hz).trans ?_
  have h := smear _ hb
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hu.1.le j)).trans_eq ?_
  rw [mul_left_comm (u^j) F,boost_volume hu.1 ht]

theorem power (hu : 0 < u) (hr : 0 < ρ) (hk : 0 < K) (l : ℕ) :
    u^((l : ℝ) + 1/2 + 1) * (K * (u*ρ)/u)^((3:ℝ)/2) =
      K^((3:ℝ)/2) * (u^(l+1) * √u) * (ρ * √ρ) := by
  rw [show K * (u*ρ)/u = K*ρ by field_simp; ring,
    show (l : ℝ) + 1/2 + 1 = ↑(l+1 : ℕ) + 1/2 by push_cast;ring,
    Real.rpow_add hu,Real.rpow_natCast,← Real.sqrt_eq_rpow, Real.mul_rpow hk.le hr.le,
    show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add hr,Real.rpow_one,← Real.sqrt_eq_rpow]
  ring

#print axioms XuGap.SpatialInsertion.sandwich
#print axioms XuGap.SpatialInsertion.contract
#print axioms XuGap.SpatialInsertion.fits
#print axioms XuGap.SpatialInsertion.box
#print axioms XuGap.SpatialInsertion.power
end SpatialInsertion
end XuGap
