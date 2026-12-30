import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Physical clover orientations. Work on a real normed space so this also
applies to the real restriction of the full complex spin-plane space. The
arrows need not commute and may depend on the chosen cutoff and period. -/
noncomputable section
namespace XuGap.Sprint103.Clover
open Finset Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inverse (1) and (6), in their prescribed order. -/
def liftCols (M : ℕ → E ≃ₗ[ℝ] E) : ℕ → E → E
  | 0 => id
  | s+1 => fun v => (M s).symm (liftCols M s v)

/-- b = L^(7/2). This removes the leading t-ratio, leaving the full fitted
one-step matrix including the errors and all spin-plane mixing. -/
def step (M : ℕ → E ≃ₗ[ℝ] E) (b : ℝ) (t : ℕ → ℝ) (s : ℕ) (u : E) :=
  (b * t (s+1) / t s) • M s u

def descend (M : ℕ → E ≃ₗ[ℝ] E) (b : ℝ) (t : ℕ → ℝ) : ℕ → E → E
  | 0 => id
  | s+1 => fun u => descend M b t s (step M b t s u)

/-- Ratio g is g_bare/g_reference. -/
def bare (M : ℕ → E ≃ₗ[ℝ] E) (b : ℝ) (t : ℕ → ℝ) (g : ℝ) (n : ℕ) (v : E) :=
  (g * t 0 / (t n * b^n)) • liftCols M n v

/-- Writing w=√a₀ and r=√L retains the physical engineering power
a_N^(1/2), including the extra a_N^(-2) relative to an elementary row. -/
theorem stencil {w r g gref : ℝ} (hw : 0 < w) (hr : 0 < r)
    (hg : 0 < g) (hgr : 0 < gref) (h : ℝ) (t : ℕ → ℝ)
    (ht : ∀ i, 0 < t i) (M : ℕ → E ≃ₗ[ℝ] E) (n : ℕ) (v : E) :
    (w / r^n * h * t n / g) • bare M (r^7) t (g/gref) n v =
      ((w/r^n)^8 * (h * t 0 / (w^7 * gref))) • liftCols M n v := by
  unfold bare
  rw [smul_smul, ← pow_mul, Nat.mul_comm 7 n, pow_mul]
  congr 1
  have hn := ht n
  field_simp
  ring

theorem telescope {b : ℝ} (hb : 0 < b) {t : ℕ → ℝ} (ht : ∀ i, 0 < t i)
    (M : ℕ → E ≃ₗ[ℝ] E) (g : ℝ) (n : ℕ) (v : E) :
    descend M b t n (bare M b t g n v) = g • v := by
  induction n with
  | zero =>
    have he : g * t 0 / (t 0 * b^0) = g := by
      have h0 := ht 0
      field_simp
    simp only [descend, bare, he, liftCols, id_eq]
  | succ s ih =>
    change descend M b t s (step M b t s (bare M b t g (s+1) v)) = _
    have he : step M b t s (bare M b t g (s+1) v) = bare M b t g s v := by
      unfold step bare
      rw [liftCols, map_smul, LinearEquiv.apply_symm_apply, smul_smul]
      congr 1
      have hs := ht s
      have hn := ht (s+1)
      rw [pow_succ]
      field_simp
      ring
    rw [he, ih]

theorem injective {b : ℝ} (hb : 0 < b) {t : ℕ → ℝ} (ht : ∀ i, 0 < t i)
    (M : ℕ → E ≃ₗ[ℝ] E) (n : ℕ) : Function.Injective (descend M b t n) := by
  induction n with
  | zero => exact Function.injective_id
  | succ s ih =>
    intro u v h
    change descend M b t s (step M b t s u) = descend M b t s (step M b t s v) at h
    have hc := div_pos (mul_pos hb (ht (s+1))) (ht s)
    exact (M s).injective (smul_right_injective E hc.ne' (ih h))

/-- A fixed bare direction has exactly one reference orientation. -/
theorem match_iff {b g : ℝ} (hb : 0 < b) (hg : 0 < g) {t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (M : ℕ → E ≃ₗ[ℝ] E) (n : ℕ) (u v : E) :
    bare M b t g n v = u ↔ v = g⁻¹ • descend M b t n u := by
  constructor
  · rintro rfl
    rw [telescope hb ht, inv_smul_smul₀ hg.ne']
  · intro h
    apply injective hb ht M n
    rw [telescope hb ht, h, smul_inv_smul₀ hg.ne']

/-- Remove an explicit scalar wave from the entire normalized step.
The residual still contains the effects of the fitted wave on kernels. -/
def residual (M : ℕ → E ≃ₗ[ℝ] E) (b : ℝ) (t z : ℕ → ℝ) (s : ℕ) (u : E) :=
  exp (-(z s / 2)) • step M b t s u

theorem attenuation {M : ℕ → E ≃ₗ[ℝ] E} {b : ℝ} {t z a : ℕ → ℝ}
    (n : ℕ) (u : E)
    (err : ∀ s < n, ∀ v : E, ‖residual M b t z s v - v‖ ≤ (1 - exp (-a s)) * ‖v‖) :
    exp (∑ s ∈ range n, (z s / 2 - a s)) * ‖u‖ ≤ ‖descend M b t n u‖ := by
  induction n generalizing u with
  | zero => simp [descend]
  | succ s ih =>
    have hr : exp (-a s) * ‖u‖ ≤ ‖residual M b t z s u‖ := by
      have hh := norm_sub_norm_le u (residual M b t z s u)
      rw [norm_sub_rev] at hh
      linarith only [hh, err s (Nat.lt_succ_self s) u]
    have he : exp (z s / 2 - a s) * ‖u‖ ≤ ‖step M b t s u‖ := by
      have h := mul_le_mul_of_nonneg_left hr (exp_pos (z s / 2)).le
      unfold residual at h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _),
        ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add, add_neg_cancel, exp_zero, one_mul] at h
      exact h
    rw [descend, sum_range_succ, exp_add, mul_assoc]
    exact (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
      (ih _ (fun i hi => err i (Nat.lt_succ_of_lt hi)))

/-- Necessary cumulative attenuation for a bounded fixed-word match. -/
theorem fixed_word {M : ℕ → E ≃ₗ[ℝ] E} {b g : ℝ} (hb : 0 < b) (hg : 0 < g)
    {t z a : ℕ → ℝ} (ht : ∀ i, 0 < t i) (n : ℕ) (u v : E)
    (matchWord : bare M b t g n v = u)
    (err : ∀ s < n, ∀ w : E, ‖residual M b t z s w - w‖ ≤ (1 - exp (-a s)) * ‖w‖) :
    exp (∑ s ∈ range n, (z s / 2 - a s)) * ‖u‖ ≤ g * ‖v‖ := by
  have h := attenuation n u err
  rw [← matchWord, telescope hb ht, norm_smul, Real.norm_eq_abs, abs_of_pos hg, matchWord] at h
  exact h

end XuGap.Sprint103.Clover
end

#print axioms XuGap.Sprint103.Clover.stencil
#print axioms XuGap.Sprint103.Clover.telescope
#print axioms XuGap.Sprint103.Clover.injective
#print axioms XuGap.Sprint103.Clover.match_iff
#print axioms XuGap.Sprint103.Clover.attenuation
#print axioms XuGap.Sprint103.Clover.fixed_word
