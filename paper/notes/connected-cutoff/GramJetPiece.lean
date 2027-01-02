import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Smooth summands with one prescribed Taylor coefficient, for Borel interpolation. -/
namespace Paper.ConnectedCutoff
open Filter
open scoped ContDiff Topology

theorem gram_jet_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (m : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedDeriv m f x‖ ≤ C := by
  have h : HasCompactSupport (iteratedFDeriv ℝ m f) := hs.iteratedFDeriv m
  have hc : Continuous (iteratedFDeriv ℝ m f) :=
    hf.continuous_iteratedFDeriv (mod_cast le_top)
  obtain ⟨C,hC⟩ := (h.isCompact_range hc).isBounded.exists_norm_le
  refine ⟨C,fun x => ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hC _ ⟨x,rfl⟩

theorem gram_jet_piece (a : ℝ) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ m : ℕ, iteratedDeriv m f 0 = if m = n then a else 0) ∧
      (∀ m : ℕ, m < n → ∀ x, ‖iteratedDeriv m f x‖ ≤ ε) ∧
      HasCompactSupport f := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let g : ℝ → ℝ := fun x => (a / n.factorial * x ^ n) * χ x
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.mul (contDiff_id.pow n)).mul χ.contDiff
  have hs : HasCompactSupport g := χ.hasCompactSupport.mul_left
  have hj (m : ℕ) : iteratedDeriv m g 0 = if m = n then a else 0 := by
    have he : g =ᶠ[𝓝 (0:ℝ)] fun x => a / n.factorial * x^n := by
      filter_upwards [χ.eventuallyEq_one] with x hx
      change χ x = 1 at hx
      exact (congrArg (fun y => (a / n.factorial * x^n) * y) hx).trans (mul_one _)
    rw [he.iteratedDeriv_eq m,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
    split
    · exact div_mul_cancel₀ _ (by positivity)
    · simp
  choose C hC using gram_jet_bound hg hs
  have small : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ m ∈ Finset.range n, d^(n-m) * C m ≤ ε := by
    apply (eventually_all_finset _).2
    intro m hm
    have hm' : m < n := Finset.mem_range.mp hm
    have ht : Tendsto (fun d : ℝ => d^(n-m) * C m) (𝓝[>] 0) (𝓝 0) := by
      have idt : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_pow (Nat.sub_ne_zero_of_lt hm'),zero_mul] using
        (idt.pow (n-m)).mul_const (C m)
    exact ht.eventually (ge_mem_nhds hε)
  have hpos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hsmall⟩ := (hpos.and small).exists
  change 0 < d at hd
  let f : ℝ → ℝ := fun x => d^n * g (d⁻¹ * x)
  have hf (m : ℕ) (x : ℝ) :
      iteratedDeriv m f x = d^n * ((d⁻¹)^m * iteratedDeriv m g (d⁻¹ * x)) := by
    have hm : ContDiff ℝ m g := hg.of_le (mod_cast le_top)
    unfold f
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul hm]
  refine ⟨f,contDiff_const.mul (hg.comp (contDiff_const.mul contDiff_id)),?_,?_,?_⟩
  · intro m
    rw [hf,mul_zero,hj]
    split
    · subst m
      rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ hd.ne',one_pow,one_mul]
    · rw [mul_zero,mul_zero]
  · intro m hm x
    rw [hf,← mul_assoc,inv_pow,← pow_sub₀ d hd.ne' hm.le,norm_mul,
      Real.norm_of_nonneg (pow_nonneg hd.le _)]
    exact (mul_le_mul_of_nonneg_left (hC m _) (pow_nonneg hd.le _)).trans
      (hsmall m (Finset.mem_range.mpr hm))
  · exact (hs.comp_homeomorph (Homeomorph.mulLeft₀ d⁻¹ (inv_ne_zero hd.ne'))).mul_left

end Paper.ConnectedCutoff
