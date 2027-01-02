import ExactContacts.JetCollect

/-! # Sorted representatives retain every original ultraviolet exponent -/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap
namespace ExactContacts.Jet

variable {tr : Trajectory} (R : Renormalization tr)

def packed : Renormalization tr where
  ren i N := collect.comp (R.ren i N)
  ren_dim i N n V h γ := by
    change collect (R.ren i N V) γ ∈ _
    by_cases u : sort γ = γ
    · conv_rhs => rw [← u,collect_at]
      refine Submodule.sum_mem _ fun δ a => ?_
      rw [← (member.mp a).length_eq]
      exact R.ren_dim i N n V h δ
    rw [collect_zero u]
    exact zero_mem _
  ren_bound n V h γ l ε e := by
    by_cases u : sort γ = γ
    · choose C t using fun δ => R.ren_bound n V h δ l ε e
      refine ⟨∑ δ ∈ orbit γ, C δ,fun i N => ?_⟩
      change ‖coeffL l (collect (R.ren i N V) γ)‖ ≤ _
      conv_lhs => rw [← u,collect_at]
      rw [map_sum,Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ a => ?_)
      rw [← (member.mp a).length_eq]
      exact t δ i N
    refine ⟨0,fun i N => ?_⟩
    change ‖coeffL l (collect (R.ren i N V) γ)‖ ≤ _
    rw [collect_zero u,map_zero,norm_zero,zero_mul]

theorem packed_row (i N : ℕ) (V : Label) (γ : Directions) :
    (packed R).ren i N V (sort γ) = ∑ δ ∈ orbit γ, R.ren i N V δ := collect_at _ _

theorem packed_zero (i N : ℕ) (V : Label) {γ : Directions} (h : sort γ ≠ γ) :
    (packed R).ren i N V γ = 0 := collect_zero h _

theorem packed_initial (i N : ℕ) (V : Label) (P : Raw)
    (h : R.ren i N V = Finsupp.single [] P) :
    (packed R).ren i N V = Finsupp.single [] P := by
  change Finsupp.mapDomain sort (R.ren i N V) = _
  rw [h,Finsupp.mapDomain_single]; rfl

end ExactContacts.Jet
