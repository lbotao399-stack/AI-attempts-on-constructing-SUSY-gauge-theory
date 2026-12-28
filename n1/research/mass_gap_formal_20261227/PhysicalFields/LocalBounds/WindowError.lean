import LocalBounds.LineError
import LocalBounds.SkewWindow

/-!
# Normalized single-site differences remain local in the same window
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {A B : Ops D} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D} {a b : Bool}

variable {P : Point s} {f : TimeTest} {ξ η : ℝ → Spacetime} {i : ℕ}

variable {A' B' : Ops D}

theorem Compose.translate_error (m : Motion s) (x : Spacetime) (i : ℕ) (A B : Ops D) :
    translateOp m x (lineError i A B) =
      lineError i (translateOp m x A) (translateOp m x B) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  let R := (coreIso (translation_bands m x)).symm
  change R.symm ((2:ℂ)^i • (A.act (R v) - B.act (R v))) =
    (2:ℂ)^i • (R.symm (A.act (R v)) - R.symm (B.act (R v)))
  rw [map_smul,map_sub]

theorem Compose.reverse_window (h : windowPair m a b A B) : windowPair m b a B A :=
  fun t ht u hu => phase_reverse (h u hu t ht)

theorem Compose.left_error (h : windowPair m a b A B) (h' : windowPair m a b A' B) (i : ℕ) :
    windowPair m a b (lineError i A A') B := by
  intro t ht u hu
  have l (X Y Z : Ops D) : (X-Y)*Z = X*Z-Y*Z := sub_mul X Y Z
  have r (X Y Z : Ops D) : X*(Y-Z) = X*Y-X*Z := mul_sub X Y Z
  have k (X Y : Ops D) (c : ℂ) : c • X-c • Y = c • (X-Y) := (smul_sub c X Y).symm
  rw [translate_error,lineError,smul_mul_assoc,l,h t ht u hu,h' t ht u hu,
    mul_smul_comm,r,k,smul_comm]

theorem Compose.right_error (h : windowPair m a b A B) (h' : windowPair m a b A B') (i : ℕ) :
    windowPair m a b A (lineError i B B') :=
  reverse_window (left_error (reverse_window h) (reverse_window h') i)

omit [CompleteSpace H] in
theorem Compose.error_split (A A' B B' : Ops D) (i : ℕ) :
    A*B - A'*B' = ((2:ℂ)^i)⁻¹ • (lineError i A A' * B) +
      ((2:ℂ)^i)⁻¹ • (A' * lineError i B B') := by
  rw [lineError,lineError,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,
    inv_mul_cancel₀ (pow_ne_zero i (by norm_num : (2:ℂ) ≠ 0)),one_smul,one_smul,sub_mul A A' B,mul_sub A' B B']
  abel

theorem Compose.width_zero : Tendsto (fun i : ℕ => ((2:ℂ)^i)⁻¹) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [norm_inv,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop

#print axioms XuGap.Compose.translate_error
#print axioms XuGap.Compose.reverse_window
#print axioms XuGap.Compose.left_error
#print axioms XuGap.Compose.right_error
#print axioms XuGap.Compose.error_split
#print axioms XuGap.Compose.width_zero
end XuGap
