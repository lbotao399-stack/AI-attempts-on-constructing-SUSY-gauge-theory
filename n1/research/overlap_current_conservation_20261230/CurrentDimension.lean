import BalanceData
import RecoverMember

/-!
# The filtration bounds of both supercurrents follow from their axial variations
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem bi_low (d : Data T) (b c : Fin 2) : T.bi T.R b c ∈ T.dim 6 :=
  Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (d.R_dim μ)

theorem current_dim (s : Seed T) (d : Data T) (μ : Fin 4) (α : Fin 2) :
    T.J μ α ∈ T.dim 7 ∧ T.Jb μ α ∈ T.dim 7 := by
  constructor
  · apply recover (T.dim 7) (fun ν => T.J ν α) _ μ
    intro b c
    change T.bi (fun ν => T.J ν α) b c ∈ T.dim 7
    rw [← sub_add_cancel (T.bi (fun ν => T.J ν α) b c)
      ((4 * T.r / 3 * eps α b) • T.lamb c), ← s.δR α b c]
    exact Submodule.add_mem _ (d.δ_dim α 6 _ (bi_low d b c)).1
      (Submodule.smul_mem _ _ (d.δ_dim c 6 _ d.φ_dim.2).2)
  · apply recover (T.dim 7) (fun ν => T.Jb ν α) _ μ
    intro b c
    have eq := s.δbR α b c
    have v := (d.δ_dim α 6 _ (bi_low d b c)).2
    rw [eq] at v
    have w := (T.dim 7).sub_mem v ((T.dim 7).smul_mem
      (4 * T.rb / 3 * epsd α c) (show T.lam b ∈ T.dim 7 from (d.δ_dim b 6 _ d.φ_dim.1).1))
    rw [add_sub_cancel_right] at w
    exact (T.dim 7).neg_mem_iff.mp w

#print axioms CurrentBalance.bi_low
#print axioms CurrentBalance.current_dim
end CurrentBalance
