import MassLift.Volume

/-! The cost of a vanishing translation depends on one additional derivative. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

theorem stays (r : ℕ) (f : Test) (v : E4) :
    gauge r (shiftT v f) ≤ gauge (r+1) f := by
  refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun j hj => ?_
  exact (shiftT_norm v f j).trans (gauge_le (Nat.le_of_lt (Finset.mem_range.1 hj)) f)

theorem displaced (n : ℕ) (f : Test) (v : E4) :
    SchwartzMap.seminorm ℂ 0 n (shiftT v f - f) ≤
      SchwartzMap.seminorm ℂ 0 (n+1) f * ‖v‖ := by
  let L := SchwartzMap.seminorm ℂ 0 (n+1) f
  have hp : 0 ≤ L := apply_nonneg _ _
  have hg : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
    (f.smooth (n+1 : ℕ)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
  have bound (x : E4) : ‖fderiv ℝ (iteratedFDeriv ℝ n f) x‖ ≤ L := by
    rw [norm_fderiv_iteratedFDeriv]
    exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f (n+1) x
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (mul_nonneg hp (norm_nonneg _))
  intro x
  have h := (convex_univ : Convex ℝ (Set.univ : Set E4)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hg y) (fun y _ => bound y) (Set.mem_univ x) (Set.mem_univ (x-v))
  have eq : iteratedFDeriv ℝ n (shiftT v f) x =
      iteratedFDeriv ℝ n f (x-v) := iteratedFDeriv_comp_sub n v x
  rw [pow_zero,one_mul,sub_eq_add_neg]
  change ‖iteratedFDeriv ℝ n (fun x => shiftT v f x + (-f : Test) x) x‖ ≤ _
  rw [iteratedFDeriv_add_apply' ((shiftT v f).smooth n).contDiffAt ((-f : Test).smooth n).contDiffAt,eq]
  have e : iteratedFDeriv ℝ n (-f : Test) x = -iteratedFDeriv ℝ n f x :=
    iteratedFDeriv_neg_apply
  rw [e, ← sub_eq_add_neg]
  simpa [L] using h

theorem change_test (r : ℕ) (f : Test) (v : E4) :
    gauge r (shiftT v f - f) ≤ gauge (r+1) f * ‖v‖ := by
  refine Seminorm.finset_sup_apply_le (mul_nonneg (apply_nonneg _ _) (norm_nonneg _)) ?_
  intro n hn
  exact (displaced n f v).trans (mul_le_mul_of_nonneg_right
    (gauge_le (show n+1 ≤ r+1 from Finset.mem_range.1 hn) _) (norm_nonneg _))

#print axioms MassLift.stays
#print axioms MassLift.displaced
#print axioms MassLift.change_test

end MassLift
end
