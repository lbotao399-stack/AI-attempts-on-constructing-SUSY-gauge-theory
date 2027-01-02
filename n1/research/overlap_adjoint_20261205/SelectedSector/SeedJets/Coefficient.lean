import SeedJets.Late

/-! Separate the deterministic post-L constants from the two inverse powers of coupling coming from the physical action. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open KernelJets (capacity speed rawRate)
open FrozenLog (Profile)
variable (χ : Profile) {N q : ℕ} {Y W D R M P g Z : ℝ} {β : ℂ}

def coefficient (N : ℕ) (D P Y : ℝ) (hW : 0 < W) :=
  max 1 (max (6*(1+D*(10*capacity P^2))) (profileRate χ N 1 Y hW))

theorem coefficient_pos (N : ℕ) (D P Y : ℝ) (hW : 0 < W) :
    0 < coefficient χ N D P Y hW := zero_lt_one.trans_le (le_max_left _ _)

theorem beta_price (hg : 0 < g) (hu : g ≤ 1) (he : ‖β*(g:ℂ)^2‖ ≤ D) (P : ℝ) :
    1+‖β‖*(10*capacity P^2) ≤ (1+D*(10*capacity P^2))*(1/g)^2 := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg] at he
  have h : ‖β‖ ≤ D*(1/g)^2 := by field_simp; exact he
  rw [add_mul,one_mul,mul_right_comm D]
  exact add_le_add (one_le_pow₀ ((le_div_iff₀ hg).mpr (by simpa))) (by gcongr)

theorem physical_rate (N : ℕ) (Y P : ℝ) (hW : 0 < W)
    (hg : 0 < g) (hu : g ≤ 1) (he : ‖β*(g:ℂ)^2‖ ≤ D) (hm : 0 ≤ M)
    (h : M ≤ (1/g)^q*Z) :
    rawRate M P β ≤ coefficient χ N D P Y hW*(1/g)^(q+2)*Z := by
  have hd := (norm_nonneg _).trans he
  have hz := hm.trans h
  refine (mul_le_mul (show speed M+speed M ≤ 6*((1/g)^q*Z) by unfold speed; linarith)
    (beta_price hg hu he P) (by positivity) (by positivity)).trans ?_
  rw [show 6*((1/g)^q*Z)*((1+D*(10*capacity P^2))*(1/g)^2) =
    6*(1+D*(10*capacity P^2))*((1/g)^q*Z)*(1/g)^2 by ring]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show
    6*(1+D*(10*capacity P^2)) ≤ coefficient χ N D P Y hW from
      le_max_of_le_right (le_max_left _ _)) hz) (sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.coefficient
#print axioms XuGap.SeedJets.coefficient_pos
#print axioms XuGap.SeedJets.beta_price
#print axioms XuGap.SeedJets.physical_rate
