import GoT.Compat
import GoT.Lib.Smear
import GoT.Stmt.SymbolBound

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.FourierTransform
open Complex Matrix Filter Topology MeasureTheory

namespace GoT.SymbolBound

open Smear

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)

theorem bound {S : Set E4} (hS : U.SpectrumIn S) (f : Test) (a b c : ℝ) (a0 : 0 ≤ a) (ab : a < b)
    (bc : b < c) (hf : ∀ p ∈ S, ‖PoincareRep.symbol f p‖ ≤ a) (v : H) :
    ‖smear U f v‖ ≤ c * ‖v‖ := by
  have b0 : 0 < b := a0.trans_lt ab
  obtain ⟨M, hM, eM⟩ := exists_root b c b0 bc
  let u : Test := 𝓕 f
  let ub : Test := SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) u
  have hub (p) : ub p = conj (u p) := rfl
  let s : Test := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) ub u
  have hs (p) : s p = ub p * u p := rfl
  have hs' (p) : s p = ((‖u p‖ ^ 2 : ℝ) : ℂ) := by
    rw [hs, hub, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  let m : E4 → ℂ := fun p => (M (‖u p‖ ^ 2) : ℂ)
  have hm : m.HasTemperateGrowth :=
    Function.HasTemperateGrowth.comp Function.Complex.hasTemperateGrowth_ofReal
      (hM.comp ((Function.hasTemperateGrowth_norm_sq ℂ).comp u.hasTemperateGrowth))
  let k : Test := SchwartzMap.smulLeftCLM ℂ m s
  have hk (p) : k p = ((‖u p‖ ^ 2 * M (‖u p‖ ^ 2) : ℝ) : ℂ) := by
    simp only [k]
    rw [SchwartzMap.smulLeftCLM_apply_apply hm, hs', smul_eq_mul]
    simp only [m]
    push_cast; ring
  let kk : Test := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) k k
  have hkk (p) : kk p = k p * k p := rfl
  -- `2 c k - k² = |u|²` on the spectrum
  have z : fn U ((2 * c : ℂ) • k + ((-1 : ℂ) • kk + (-1 : ℂ) • s)) v = 0 := by
    refine fn_zero U hS _ {p | b ^ 2 ≤ ‖u (freq p)‖ ^ 2} ?_ ?_ (fun p hp => ?_) v
    · exact isClosed_le continuous_const ((u.continuous.comp freq_continuous).norm.pow 2)
    · rw [Set.disjoint_left]
      intro p hp hpS
      have h1 := hf p hpS
      rw [symbol_eq] at h1
      have h2 : ‖u (freq p)‖ ^ 2 ≤ a ^ 2 := by gcongr
      have h3 : a ^ 2 < b ^ 2 := by gcongr
      exact absurd (hp.trans h2) (not_le.mpr h3)
    · have := eM _ (sq_nonneg ‖u (freq p)‖) (not_le.mp hp).le
      have t := congrArg (fun r : ℝ => (r : ℂ)) this
      simp only [GoT.add_apply, GoT.smul_apply, hkk, hk, hs', smul_eq_mul]
      push_cast at t ⊢
      linear_combination t
  rw [fn_add, fn_add, fn_smul, fn_smul, fn_smul] at z
  have e1 : ⟪fn U k v, fn U k v⟫_ℂ = ⟪v, fn U kk v⟫_ℂ := by
    rw [fn_adjoint U k k (fun p => by rw [hk, Complex.conj_ofReal]), fn_mul U k k kk hkk]
  have e2 : ⟪fn U u v, fn U u v⟫_ℂ = ⟪v, fn U s v⟫_ℂ := by
    rw [fn_adjoint U u ub hub, fn_mul U ub u s hs]
  have e3 := congrArg (fun w => (⟪v, w⟫_ℂ).re) z
  have e4 : ‖(c : ℂ) • v - fn U k v‖ ^ 2 =
      c ^ 2 * ‖v‖ ^ 2 - 2 * (c * (⟪v, fn U k v⟫_ℂ).re) + ‖fn U k v‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, norm_smul, inner_smul_left]
    simp [mul_pow]
  have n1 : ‖fn U k v‖ ^ 2 = (⟪v, fn U kk v⟫_ℂ).re := by
    rw [← e1]; exact norm_sq_eq_re_inner (𝕜 := ℂ) _
  have n2 : ‖fn U u v‖ ^ 2 = (⟪v, fn U s v⟫_ℂ).re := by
    rw [← e2]; exact norm_sq_eq_re_inner (𝕜 := ℂ) _
  simp only [inner_add_right, inner_smul_right, inner_zero_right] at e3
  simp at e3
  rw [← fn_symbol]
  have c0 : 0 ≤ c := (b0.trans bc).le
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  change ‖fn U u v‖ ^ 2 ≤ _
  nlinarith [sq_nonneg ‖(c : ℂ) • v - fn U k v‖]

end GoT.SymbolBound

theorem GoT.Proof.SymbolBound : GoT.Stmt.SymbolBound := by
  intro H _ _ _ U S _ hS f C hC v
  change ‖GoT.Smear.smear U f v‖ ≤ C * ‖v‖
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · have : v = 0 := GoT.Smear.eq_zero_of_smear U v fun g => hS g (Set.disjoint_empty _) v
    simp [this, GoT.Smear.smear]
  · have C0 : 0 ≤ C := (norm_nonneg _).trans (hC p hp)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have δ0 : 0 < ε / (‖v‖ + 1) := by positivity
    have := GoT.SymbolBound.bound U hS f C (C + ε / (‖v‖ + 1) / 2) (C + ε / (‖v‖ + 1)) C0
      (by linarith) (by linarith) hC v
    refine this.trans ?_
    have : ε / (‖v‖ + 1) * ‖v‖ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    linarith
