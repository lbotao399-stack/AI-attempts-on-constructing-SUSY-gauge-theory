import BalanceData

/-!
# Dimension bounds for the two improvement tensors
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem div_dim (d : Data T) : T.divR ∈ T.dim 8 :=
  Submodule.sum_mem _ fun μ _ => d.der_dim μ 6 _ (d.R_dim μ)

theorem first_dim (d : Data T) (μ ν) : T.C1 μ ν ∈ T.dim 8 := by
  refine (T.dim 8).sub_mem (d.der_dim ν 6 _ (d.R_dim μ)) ?_
  split
  · exact div_dim d
  · exact (T.dim 8).zero_mem

theorem third_dim (d : Data T) (μ ν) : T.C3 μ ν ∈ T.dim 8 :=
  Submodule.sum_mem _ fun ρ _ => Submodule.sum_mem _ fun σ _ =>
    Submodule.smul_mem _ _ (d.der_dim ρ 6 _ (d.R_dim σ))

#print axioms CurrentBalance.div_dim
#print axioms CurrentBalance.first_dim
#print axioms CurrentBalance.third_dim
end CurrentBalance
