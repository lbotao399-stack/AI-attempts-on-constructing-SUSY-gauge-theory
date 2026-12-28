import PhysicalAxes
import XuGap.TensorGap

/-!
# A uniform odd estimate from ordinary local columns

Use the boost parameter u, the physical cutoff u/r and the energy
unit r. The time test and locality radius refer to units of r.
-/
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
namespace SpatialInsertion

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4800

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "OpH" => H →L[ℂ] H
variable {F K C U u ρ r L : ℝ} {n : Spatial}

theorem scaled_box {A : Momentum → OpH} {D : Spatial → OpH} (l : ℕ)
    (f : CompactTransfer) (hu : u ∈ Ioc (0:ℝ) 1) (hρ : 0 < ρ) (hr : 0 < r)
    (hk : 0 < K) (small : ∀ k, f.f k ≠ 0 → ‖k‖ ≤ K*(u/r*ρ))
    (cost : (∫ x, ‖inverseKernel f.test x‖) ≤ L)
    (T : Spatial ≃ₗᵢ[ℝ] Spatial) (axis : T (EuclideanSpace.single 2 1) = n)
    (ca : Continuous A) (ba : ∀ z, ‖A z‖ ≤ U) (dc : Continuous D) (bd : ∀ y, ‖D y‖ ≤ C)
    (cov : ∀ z, ∃ push : (OpH) →L[ℂ] (OpH), ‖push‖ ≤ 1 ∧
      ∀ y, A (z + pull T n u r y) = (↑(u^((l:ℝ)+1/2)) : ℂ) • push (D y))
    (hf : 0 ≤ F)
    (smear : ∀ b : Fin 3 → ℝ, (∀ i, 0 < b i) →
      ‖∫ y, boxKernel spatialKernel b 0 y • D y‖ ≤ F * √(b 0 * b 1 * b 2)) :
    ‖offsetRead A 0 f‖ ≤ (L * F * K^((3:ℝ)/2)) *
      (u^(l+1) * √u) * (ρ * √ρ) := by
  have h := box f hu (mul_pos hk (mul_pos hu.1 hρ)) (pull_cont T n u r)
    (phase T axis hr f small) ca ba dc bd
    cov smear
  rw [power hu.1 hρ hk l] at h
  have hu' := hu.1
  exact h.trans ((mul_le_mul_of_nonneg_right cost (by positivity)).trans_eq (by ring))

theorem decrease (hu : u ∈ Ioc (0:ℝ) 1) (hρ : 0 < ρ)
    (l : ℕ) (hl : 1 ≤ l) (hL : 0 ≤ L) :
    L * (u^(l+1) * √u) * (ρ * √ρ) ≤ L * (u^2 * √u) * (ρ * √ρ) := by
  have hu' := hu.1
  have pow : u^(l+1) ≤ u^2 := pow_le_pow_of_le_one hu.1.le hu.2 (by omega)
  gcongr

omit [CompleteSpace H] in
theorem translated {A : Momentum → OpH} {D : Spatial → OpH}
    {d : Spatial → Momentum} {j : ℝ}
    (τ : Translations H) (V : OpH)
    (eq : ∀ x, A x = τ.orbit V (coordinates x))
    (B W : OpH) (hb : ‖B‖ ≤ 1) (hw : ‖W‖ ≤ 1)
    (at_zero : ∀ y, A (d y) = (↑(u^j):ℂ) • (B * D y * W)) :
    ∀ z, ∃ push : (OpH) →L[ℂ] (OpH), ‖push‖ ≤ 1 ∧
      ∀ y, A (z + d y) = (↑(u^j):ℂ) • push (D y) := by
  intro z
  let X := τ.L (coordinates z) * B
  let Y := W * τ.R (coordinates z)
  have hx : ‖X‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (τ.normL _)).trans hb)
  have hy : ‖Y‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (τ.normR _)).trans hw)
  refine ⟨ContinuousLinearMap.mulLeftRight ℂ (OpH) X Y,sandwich X Y hx hy,?_⟩
  intro y
  change A _ = _ • (X * D y * Y)
  have t : A (z + d y) = τ.L (coordinates z) * A (d y) * τ.R (coordinates z) := by
    simp only [eq,Translations.orbit,map_add,τ.mulL,τ.mulR,mul_assoc]
  rw [t,at_zero]
  simp only [X,Y,mul_smul_comm,smul_mul_assoc,mul_assoc]

#print axioms XuGap.SpatialInsertion.scaled_box
#print axioms XuGap.SpatialInsertion.decrease
#print axioms XuGap.SpatialInsertion.translated
end SpatialInsertion
end XuGap
