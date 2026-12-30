import CoreMonomial
import CoreJoint

/-!
# Diagonal approximation along the countable list of momentum words
-/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace LocalCore
variable {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

theorem diagonal (U : PoincareRep H) (W : Submodule ℂ U.smooth) (s : Stable U W)
    (d : Total U W) (v : U.smooth) :
    ∃ u : ℕ → U.smooth, (∀ n, u n ∈ W) ∧ ∀ l,
      Tendsto (fun n => (monomial U l (v-u n) : H)) atTop (𝓝 0) := by
  have b := fun n : ℕ => joint U W s d
    (fun j : Fin (n+1) => monomial U (enumerate j.val))
    (fun _ => monomial_mem _ _) v (1/((n:ℝ)+1)) (by positivity)
  choose u hu e using b
  refine ⟨u,hu,fun l => ?_⟩
  obtain ⟨i,rfl⟩ := surj l
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop i] with n hn
  exact (e n ⟨i,Nat.lt_succ_of_le hn⟩).le

#print axioms LocalCore.diagonal
end LocalCore
