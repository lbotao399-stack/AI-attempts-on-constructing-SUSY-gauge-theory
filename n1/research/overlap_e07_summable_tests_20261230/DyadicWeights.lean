import Mathlib.Analysis.PSeries

/-!
# A quantitative Fourier majorant in every dimension

Count the whole box once for each *dyadic* scale. One derivative beyond
the dimension suffices. This also works for the empty frequency tuple.
-/
noncomputable section
open Finset
namespace E07.Review
variable {p : ℕ}

def freq (v : Fin p → ℤ) : ℕ := univ.sup (fun i => (v i).natAbs)

private def level (v : Fin p → ℤ) := Nat.log 2 (freq v + 1)

private theorem freq_lt (v : Fin p → ℤ) (i : Fin p) :
    (v i).natAbs < 2 * 2 ^ level v := by
  have h : (v i).natAbs ≤ freq v := le_sup (f := fun k => (v k).natAbs) (mem_univ i)
  have h' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (freq v + 1)
  rw [pow_succ] at h'
  unfold level
  omega

private abbrev Boxes (p : ℕ) := Σ k : ℕ, Fin p → Fin (4 * 2 ^ k)
private def box (v : Fin p → ℤ) : Boxes p :=
  ⟨level v, fun i => ⟨(v i + ((2 * 2 ^ level v : ℕ) : ℤ)).toNat, by
    have h := freq_lt v i
    omega⟩⟩

private def unpack (u : Boxes p) : Fin p → ℤ :=
  fun i => ((u.2 i).val : ℤ) - ((2 * 2 ^ u.1 : ℕ) : ℤ)

private theorem box_injective : Function.Injective (box (p := p)) := by
  have inv : Function.LeftInverse (unpack (p := p)) box := by
    intro v
    funext i
    change (((v i + ((2 * 2 ^ level v : ℕ) : ℤ)).toNat : ℤ) -
      ((2 * 2 ^ level v : ℕ) : ℤ)) = v i
    have h := freq_lt v i
    omega
  exact inv.injective

def cost (v : Fin p → ℤ) : ℝ := 1 / ((freq v : ℝ) + 1) ^ (p+1)

theorem dyadic_cost (p : ℕ) :
    Summable (cost (p := p)) ∧ (∑' v : Fin p → ℤ, cost v) ≤ 2 * 4^p := by
  let w (u : Boxes p) : ℝ := 1 / ((2:ℝ)^u.1) ^ (p+1)
  have hw (u : Boxes p) : 0 ≤ w u := by unfold w; positivity
  have sum : HasSum (fun k : ℕ => ∑' j : Fin p → Fin (4 * 2 ^ k), w ⟨k,j⟩)
      (2 * 4^p) := by
    have gg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).mul_left ((4:ℝ)^p)
    convert gg using 1
    · funext k
      rw [tsum_fintype]
      simp only [w, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [mul_pow, pow_succ, one_div, one_div, inv_pow]
      field_simp
      rw [mul_assoc]
    · ring
  have total : Summable w := (summable_sigma_of_nonneg hw).mpr
    ⟨fun _ => (hasSum_fintype _).summable, sum.summable⟩
  have bound (v : Fin p → ℤ) : cost v ≤ w (box v) := by
    have hr : (2 : ℝ)^level v ≤ (freq v : ℝ) + 1 := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero (freq v))
    exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < (2^level v)^(p+1))
      (pow_le_pow_left₀ (by positivity) hr (p+1))
  have major := total.comp_injective (i := box (p := p)) box_injective
  have h : Summable (cost (p := p)) :=
    Summable.of_nonneg_of_le (by intro v; unfold cost; positivity) bound major
  refine ⟨h,?_⟩
  refine (h.tsum_le_tsum_of_inj box box_injective (fun u _ => hw u) bound total).trans ?_
  rw [total.tsum_sigma, sum.tsum_eq]

#print axioms E07.Review.freq
#print axioms E07.Review.cost
#print axioms E07.Review.dyadic_cost
end E07.Review
