import SeedJets.Coefficient

/-! The three smooth rates are linear in the chart speed. Their common post-L price is independent of the coupling. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open KernelJets (capacity speed rawRate)
open FrozenLog (Profile)
variable (χ : Profile) {N q : ℕ} {Y W D R M P g Z : ℝ} {β : ℂ}

theorem linear_rate (N : ℕ) (Y : ℝ) (hW : 0 < W) (hR : 0 ≤ R) :
    profileRate χ N R Y hW = profileRate χ N 1 Y hW*R := by
  unfold profileRate ProtectedIntegral.charge
  simp only [one_mul,max_mul_of_nonneg _ _ hR,mul_comm R]

theorem kinematic_rate (N : ℕ) (D P : ℝ) (hW : 0 < W)
    (hg : 0 < g) (hu : g ≤ 1) (hR : 0 ≤ R) (h : R ≤ (1/g)^q*Z) :
    profileRate χ N R Y hW ≤ coefficient χ N D P Y hW*(1/g)^(q+2)*Z := by
  rw [linear_rate χ N Y hW hR]
  have e := coefficient_pos χ N D P Y hW
  have hz := hR.trans h
  have hi : 1 ≤ (1/g)^2 := one_le_pow₀ ((le_div_iff₀ hg).mpr (by simpa))
  have hi' : profileRate χ N 1 Y hW ≤ coefficient χ N D P Y hW :=
    le_max_of_le_right (le_max_right _ _)
  refine (mul_le_mul hi' h hR e.le).trans ?_
  refine (le_mul_of_one_le_right (mul_nonneg e.le hz) hi).trans ?_
  exact le_of_eq (by ring)

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.linear_rate
#print axioms XuGap.SeedJets.kinematic_rate
