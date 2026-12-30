import SlbRateClaim
import SlbEnd

/-! Absorb the additive two cells into a prefactor and the remaining
cell factors into the single-insertion growth rate. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
open OsReflection
namespace SlabFields

theorem cost {L C ρ : ℝ} {m n : ℕ} (l : 0 ≤ L) (c : 1 ≤ C) (r : 0 ≤ ρ)
    (h : m ≤ 2*n+2) :
    L * C^m * ρ^(2*n : ℕ) ≤ (L * C^2) * ((C*ρ)^2)^n := by
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ c h) l) (by positivity : 0 ≤ ρ^(2*n))).trans_eq ?_
  rw [pow_add,← pow_mul,mul_pow]
  ring

theorem chess : ChessClaim := by
  intro W K S k
  letI := S.normed
  letI := S.inner
  letI := S.complete
  intro A D C ρ c r a g
  apply words S k A D (C*ρ) (mul_nonneg (zero_le_one.trans c) r) a
  intro i
  obtain ⟨L,l,b⟩ := g i
  refine ⟨L * C^2,?_⟩
  filter_upwards [b] with j h
  obtain ⟨m,q,e⟩ := h
  exact e.trans (cost l c r q)

#print axioms SlabFields.cost
#print axioms SlabFields.chess
end SlabFields
