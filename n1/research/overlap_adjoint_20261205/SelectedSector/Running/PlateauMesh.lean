import SelectedSector.ResidualEnvelope

/-! Each step on plateau j advances the original depth by k(j).
The plateau starts at original depth b, increasing depth s.
The reference spacing remains the one in the common length unit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000


structure Plateaus where
  n₀ : ℕ
  even : Even n₀
  floor : 2 ≤ n₀
  L₁ : ℕ
  large : 2 ≤ L₁
  k : ℕ → ℕ
  pos : ∀ j, 0 < k j
  divides : ∀ j, k j ∣ k (j+1)
  θ : ℕ → ℝ
  lower : ∀ j, 0 < θ j
  upper : ∀ j, θ j < 1

variable (P : Plateaus)

def Plateaus.cut (j b s n : ℕ) : Mesh where
  n₀ := P.n₀
  n₀_even := P.even
  n₀_min := P.floor
  oldRatio := P.L₁
  old_min := P.large
  oldDepth := b + P.k j*n
  L := P.L₁ ^ P.k j
  ratio := P.large.trans (Nat.le_self_pow (P.pos j).ne' _)
  N := s+n
  θ := P.θ j
  lower := P.lower j
  upper := P.upper j

theorem Plateaus.scale (j b s n : ℕ) :
    (P.cut j b s n).steps = (P.cut j b s 0).steps * (P.L₁ ^ P.k j)^n := by
  simp only [Mesh.steps,cut,mul_zero,add_zero,pow_add,pow_mul,mul_assoc]

theorem Plateaus.log_bound (j b s : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      Real.log (1 / (P.cut j b s n).spacing) ≤ C * ((s+n:ℕ):ℝ) := by
  have hb := (P.cut j b s 0).log_pos
  rw [Mesh.log_inverse] at hb
  simp only [cut,mul_zero,add_zero] at hb
  have hL : 1 < (P.L₁:ℝ) := by exact_mod_cast (show 1 < P.L₁ from P.large)
  have h₀ : 0 ≤ (P.k j:ℝ)*Real.log P.L₁ :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_pos hL).le
  refine ⟨Real.log P.n₀ + b*Real.log P.L₁ + P.k j*Real.log P.L₁,?_⟩
  intro n hn
  have h₁ : (1:ℝ) ≤ ((s+n:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ s+n by omega)
  have h₂ : (n:ℝ) ≤ ((s+n:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left n s
  rw [Mesh.log_inverse]
  simp only [cut,Nat.cast_add,Nat.cast_mul]
  have h₃ := le_mul_of_one_le_right hb.le h₁
  have h₄ := mul_le_mul_of_nonneg_left h₂ h₀
  push_cast at h₃ h₄
  linarith only [h₃,h₄]

#print axioms XuGap.SelectedSector.Plateaus
#print axioms XuGap.SelectedSector.Plateaus.cut
#print axioms XuGap.SelectedSector.Plateaus.scale
#print axioms XuGap.SelectedSector.Plateaus.log_bound
end XuGap.SelectedSector
