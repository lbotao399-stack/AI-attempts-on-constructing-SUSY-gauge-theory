import WardLib.StressTable
/-! Upstream's `fzStress`, built from the axial current of `SYM`, is the real-time stress tensor (after `ward_gap/StressMatch.lean`). -/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
namespace GoT.StressMatch
open Theory StressPairs

section scale
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
/-- `fzStress` without its normalization. -/
def fz1 (p : Slot → Slot → V) : Slot → Slot → V := fun x y => (p x y + p y x) +
  (eps x.1 y.1 * eps x.2 y.2) • traceCorrection fun x y => p x y + p y x

theorem fz_scale (Q b : Fin 2 → Module.End ℂ V) (D : Fin 2 → Fin 2 → Module.End ℂ V) (J : Fin 2 → Fin 2 → V) (κ : ℝ)
    (s : ℂ) (p : Slot → Slot → V) (h : ∀ x y, currentPair Q b D J x y = s • p x y) (j k : Fin 4) :
    readTwo (fzStress Q b D J κ) j k = ((2 * I * (κ : ℂ))⁻¹ * s) • readTwo (fz1 p) j k := by
  have e : fzStress Q b D J κ = fun x y => ((2 * I * (κ : ℂ))⁻¹ * s) • fz1 p x y := by
    funext x y
    simp only [fzStress, traceCorrection, currentStress, h, fz1]
    module
  have r (μ) (v : Slot → V) (t : ℂ) : pauliRead μ (fun x => t • v x) = t • pauliRead μ v := by
    unfold pauliRead; split_ifs <;> module
  unfold readTwo
  rw [e]
  simp only [r]
end scale

variable {T : Theory}
/-- The bracket of `pair_val`. -/
def pv (T : Theory) (x y : Slot) : T.L :=
  (sg y.1 * sg y.2 * sg x.1 * sg x.2) • body T (1 - y.2) (1 - y.1) (1 - x.2) (1 - x.1)

theorem C3_anti (T : Theory) (μ ν) : T.C3 μ ν = -T.C3 ν μ := by
  simp only [C3, lc_eq, lcZ_tab, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> simp [tab] <;> module

/-- The symmetric sum in the pair of slots, with `C3` gone. -/
theorem pv_sym (h : Core T) (x y : Slot) : pv T x y + pv T y x =
    (sg y.1 * sg y.2 * sg x.1 * sg x.2) • ((4 : ℂ) • ∑ μ, ∑ ν, (tm μ (1 - x.2) (1 - x.1) * tm ν (1 - y.2) (1 - y.1)) • T.Θ μ ν +
      (4 / 3 * (eps (1 - y.2) (1 - x.2) * epsd (1 - y.1) (1 - x.1) + eps (1 - x.2) (1 - y.2) * epsd (1 - x.1) (1 - y.1))) •
        ∑ μ, T.Θ μ μ) := by
  have sw : ∑ μ, ∑ ν, (tm μ (1 - y.2) (1 - y.1) * tm ν (1 - x.2) (1 - x.1)) • (T.Θ μ ν + (1 / 4 : ℂ) • T.C3 μ ν) =
      ∑ μ, ∑ ν, (tm μ (1 - x.2) (1 - x.1) * tm ν (1 - y.2) (1 - y.1)) • (T.Θ μ ν - (1 / 4 : ℂ) • T.C3 μ ν) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [h.Θ_symm ν μ, C3_anti T ν μ]
    module
  have ad : ∑ μ, ∑ ν, (tm μ (1 - x.2) (1 - x.1) * tm ν (1 - y.2) (1 - y.1)) • (T.Θ μ ν + (1 / 4 : ℂ) • T.C3 μ ν) +
      ∑ μ, ∑ ν, (tm μ (1 - x.2) (1 - x.1) * tm ν (1 - y.2) (1 - y.1)) • (T.Θ μ ν - (1 / 4 : ℂ) • T.C3 μ ν) =
      (2 : ℂ) • ∑ μ, ∑ ν, (tm μ (1 - x.2) (1 - x.1) * tm ν (1 - y.2) (1 - y.1)) • T.Θ μ ν := by
    simp only [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    module
  simp only [pv, body]
  rw [sw]
  have q (X : T.L) : (4 : ℂ) • X = (2 : ℂ) • ((2 : ℂ) • X) := by module
  rw [q, ← ad]
  module

set_option maxHeartbeats 2000000 in
/-- Upstream's upper stress tensor without its normalization. -/
theorem fz1_eq (h : Core T) (j : Fin 4) :
    ((hookSign j * hookSign 0 : ℝ) : ℂ) • readTwo (fz1 (pv T)) j 0 = (-4 : ℂ) • real T j 0 := by
  have t10 := h.Θ_symm 1 0; have t20 := h.Θ_symm 2 0; have t30 := h.Θ_symm 3 0
  have t21 := h.Θ_symm 2 1; have t31 := h.Θ_symm 3 1; have t32 := h.Θ_symm 3 2
  have s1 : (1 : Fin 2) - 1 = 0 := rfl
  have s0 : (1 : Fin 2) - 0 = 1 := rfl
  unfold readTwo pauliRead real
  simp only [fz1, traceCorrection, pv_sym h]
  fin_cases j <;>
    simp [hookSign, epsd, eps, sg, tm, pauli, Fin.sum_univ_four, t10, t20, t30, t21, t31, t32, s1, s0,
      Matrix.one_apply, -Prod.mk_zero_zero, -Prod.mk_one_one] <;>
    match_scalars <;> ring_nf

/-- **Q-d.** Upstream's upper stress tensor is `2c/κ` times the real-time stress tensor of `SYM`,
with no improvement term left. With `κ = 2c` it is equal to it. Only the column `k = 0`, which the charge needs. -/
theorem stress_match (LA : Stmt.LabelAlgebra) (h : Core T) (p n : ℂ)
    (hn : p * p * (n * n) * T.a = 2 * I) (c κ : ℝ) (hκ : κ ≠ 0) (j : Fin 4) :
    ((hookSign j * hookSign 0 : ℝ) : ℂ) •
      readTwo (fzStress (Q T p n) (bar T p n) (deriv T p n) (J T c) κ) j 0 =
        (2 * c / κ : ℂ) • real T j 0 := by
  have k0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  rw [fz_scale _ _ _ _ κ (-I * c) (pv T) (fun x y => by rw [pair_val LA h p n hn c, pv, smul_smul]), smul_comm, fz1_eq h,
    smul_smul]
  congr 1
  rw [mul_inv, mul_inv, Complex.inv_I]
  field_simp
  linear_combination (-4 * (c : ℂ) * κ) * I_sq

end GoT.StressMatch
#print axioms GoT.StressMatch.stress_match
