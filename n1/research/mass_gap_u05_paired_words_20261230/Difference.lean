import LatticeDag.Bounds

/-! A quantitative estimate for translating a smooth profile in each derivative order. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT LatticeGap LatticeDag.BoundsSplit
open scoped ContDiff

def boundD (f : Test) (k : ℕ) := SchwartzMap.seminorm ℂ 0 (k + 1) f

theorem difference (f : Test) (k : ℕ) (x v : E4) :
    ‖iteratedFDeriv ℝ k (⇑(shiftT v f - f)) x‖ ≤ boundD f k * ‖v‖ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ k f) :=
    (f.smooth' : ContDiff ℝ ∞ f).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top k)
  have hb (z : E4) : ‖fderiv ℝ (iteratedFDeriv ℝ k f) z‖ ≤ boundD f k := by
    rw [norm_fderiv_iteratedFDeriv]
    simpa [boundD] using SchwartzMap.le_seminorm ℂ 0 (k+1) f z
  have h := (convex_univ : Convex ℝ (Set.univ : Set E4)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z _ => hb z) (Set.mem_univ x) (Set.mem_univ (x-v))
  change ‖iteratedFDeriv ℝ k (⇑(shiftT v f) - ⇑f) x‖ ≤ _
  have e : iteratedFDeriv ℝ k (shiftT v f) x =
      iteratedFDeriv ℝ k f (x - v) := iteratedFDeriv_comp_sub k v x
  rw [GoT.iteratedFDeriv_sub_apply ((shiftT v f).smooth k).contDiffAt
    (f.smooth k).contDiffAt,e]
  simpa only [sub_right_comm,sub_self,zero_sub,norm_neg] using h

#print axioms PairedWords.boundD
#print axioms PairedWords.difference

end PairedWords
end
