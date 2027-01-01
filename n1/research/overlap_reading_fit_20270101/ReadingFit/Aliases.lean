import ReadingFit.Box
import ReadingFit.Wilson

/-! Finite four-dimensional aliases, with the representative in the positive period for each component. All nonprincipal denominators at the origin are strictly positive. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
namespace ReadingFit

abbrev Alias (M : ℕ) := Fin 4 → Fin M

def folded {M : ℕ} (r : Alias M) (p : Vector4) (μ : Fin 4) : ℝ :=
  (p μ + 2 * π * (r μ).val) / M

def scale (M : ℕ) (p : Vector4) (μ : Fin 4) := p μ / M

variable {M : ℕ} [NeZero M]

theorem central (p : Vector4) : folded (M:=M) 0 p = scale M p := by
  ext μ
  simp [scale,folded]

theorem off_cos {t : ℝ} (a : 0 < t) (b : t < 2 * π) : 0 < 1 - cos t := by
  have e := Real.sin_pos_of_pos_of_lt_pi (show 0 < t/2 by linarith)
    (show t/2 < π by linarith)
  have r := Real.cos_two_mul' (t/2)
  rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at r
  nlinarith [Real.sin_sq_add_cos_sq (t/2),sq_pos_of_pos e]

theorem alias_ne {r : Alias M} (hr : r ≠ 0) :
    0 < omegaW (folded r 0) + kappa (folded r 0) := by
  obtain ⟨μ,hμ⟩ := Function.ne_iff.mp hr
  have h : 0 < (r μ).val := Nat.pos_of_ne_zero (fun e => hμ (Fin.ext e))
  have m : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  have f : ((r μ).val:ℝ) < M := by exact_mod_cast (r μ).isLt
  have a : 0 < folded r 0 μ := by simp [folded]; positivity
  have b : folded r 0 μ < 2*π := by
    simp only [folded,Pi.zero_apply,zero_add]
    exact (div_lt_iff₀ m).mpr (mul_lt_mul_of_pos_left f (by positivity))
  have v := (off_cos a b).trans_le (Finset.single_le_sum
    (f:=fun i => 1-cos (folded r 0 i)) (fun _ _ => sub_nonneg.mpr (Real.cos_le_one _))
    (Finset.mem_univ μ))
  unfold kappa
  linarith [omega_ge (folded r 0)]

end ReadingFit

#print axioms ReadingFit.central
#print axioms ReadingFit.off_cos
#print axioms ReadingFit.alias_ne
