import GradedCut
import ShellSum

/-!
# Division on a compact patch before dilation

No inverse of the chiral root occurs in a one-point estimate.
The normalized reciprocal needs no extension through the origin.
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


open Compose UniformGradient
variable {g : Generators m} {φ : Grading s} {z : Z} {v : ℂ} {I : Finset UniformGradient.Chart}
    {ρ u M R : ℝ} {d : ℕ} {W : ℕ → Ops D}


def quotient (z : Z) (f : CompactTransfer) (nz : ∀ k ∈ tsupport f.f, rayCoordinate z k ≠ 0) :
    CompactTransfer where
  f k := f.f k * (rayCoordinate z k : ℂ)⁻¹
  smooth := patch_reciprocal f.smooth (rayCoordinate z) nz
  compact := f.compact.mul_right

theorem profile (f : CompactTransfer) :
    ∃ K : ℝ, 0 < K ∧ ∀ e ρ : ℝ, 0 < e → 0 < ρ →
      (∀ k, (atScale f e ρ).f k ≠ 0 → ‖k‖ ≤ K*(e*ρ)) ∧
      kernelNorm (atScale f e ρ) = kernelNorm f := by
  obtain ⟨M,hm⟩ := f.compact.isBounded.exists_norm_le
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _),fun e ρ he hr => ⟨?_,kernel_dilation _ _⟩⟩
  intro k hk
  have h := hm _ (rescaled_support f e ρ (subset_closure (s := Function.support _) hk))
  rw [ratio_eq he hr,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div] at h
  exact (div_le_iff₀ (mul_pos he hr)).mp (h.trans (le_max_right _ _))

theorem quotient_symbol (f : CompactTransfer) (nz : ∀ k ∈ tsupport f.f, rayCoordinate z k ≠ 0)
    (he : 0 < e) (hr : 0 < ρ) (k : Momentum) :
    (atScale (quotient z f nz) e ρ).f k * (rayCoordinate z k : ℂ) =
      (↑(e*ρ) : ℂ) * (atScale f e ρ).f k := by
  by_cases hk : (atScale f e ρ).f k = 0
  · change (atScale f e ρ).f k * _ * _ = _
    rw [hk,zero_mul,zero_mul,mul_zero]
  have a := nz _ (rescaled_support f e ρ (subset_closure (s := Function.support _) hk))
  rw [map_smul,smul_eq_mul] at a
  have b := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul a)
  simp only [atScale,dilate,quotient,map_smul,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_inv,mul_inv_rev,inv_inv,ratio_eq he hr]
  field_simp
  exact mul_comm _ _

theorem divided (g : Generators m) (f : CompactTransfer)
    (nz : ∀ k ∈ tsupport f.f, rayCoordinate z k ≠ 0) (he : 0 < e) (hr : 0 < ρ) (Y : OpH) :
    let X := operatorTest m e (atScale (quotient z f nz) e ρ) Y
    cutDirection g he.le z * X - X * cutDirection g he.le z =
      (↑(e*ρ) : ℂ) • operatorTest m e (atScale f e ρ) Y := by
  dsimp only
  apply smul_right_injective (OpH) Complex.I_ne_zero
  dsimp only
  rw [← cut_partial,transfer_derivative g he,← transfer_line m e Y,
    ← map_smul (transferLine m e Y) (↑(e*ρ) : ℂ) (atScale f e ρ).f]
  apply congrArg (fun f => Complex.I • transferLine m e Y f)
  funext k
  exact quotient_symbol f nz he hr k

#print axioms XuGap.EnergyUnits.profile
#print axioms XuGap.EnergyUnits.quotient_symbol
#print axioms XuGap.EnergyUnits.divided
end EnergyUnits
end XuGap
