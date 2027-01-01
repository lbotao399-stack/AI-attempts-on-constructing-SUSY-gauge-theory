import TargetBilinearContacts.Signed

/-! Use two translated bump families. The fine family partitions the support of the compact test for the physical period. -/

namespace TargetBilinearContacts
open Paper Filter TargetReconstruction
open scoped Real ContDiff Topology ComplexOrder
noncomputable section
variable {d h : ℝ}
theorem finite_tiles (hd : 0 < d) (hh : 0 < h) :
    ∃ S : Finset Cell, ∀ x ∈ tsupport (profile hd),
       ∀ m ∉ S, (window hh) (x + move h m) = 0 := by
  classical
  choose A k using box hh
  obtain ⟨F,_,e⟩ := (profile_support hd).elim_nhds_subcover (fun x => Metric.ball x 1)
    (fun _ _ => Metric.ball_mem_nhds _ zero_lt_one)
  refine ⟨F.biUnion A,?_⟩
  intro x hx m hm
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (e hx)
  exact k y x hxy m (fun f => hm (Finset.mem_biUnion.mpr ⟨y,hy,f⟩))

def tiles (hd : 0 < d) (hh : 0 < h) : Finset Cell := (finite_tiles hd hh).choose

def patch (hd : 0 < d) (hh : 0 < h) (i : Cell) : Test :=
  (show HasCompactSupport (fun x => profile hd x * profile hh (x + move h i)) from
    (profile_support hd).mul_right (f' := fun x => profile hh (x + move h i))).toSchwartzMap
    ((profile_smooth hd).mul ((profile_smooth hh).comp (contDiff_id.add contDiff_const)))

theorem patch_support (hd : 0 < d) (hh : 0 < h) (i : Cell) :
    HasCompactSupport (patch hd hh i : Space → ℂ) :=
  (profile_support hd).mul_right (f' := fun x => profile hh (x + move h i))

theorem tile_sum (hd : 0 < d) (hh : 0 < h) (x : Space) :
    ∑ i ∈ tiles hd hh, patch hd hh i x = profile hd x := by
  change (∑ i ∈ tiles hd hh, profile hd x * profile hh (x + move h i)) = _
  rw [← Finset.mul_sum]
  by_cases z : profile hd x = 0
  · simp [z]
  have b := (finite_tiles hd hh).choose_spec x (subset_tsupport _ z)
  have r : denom hh x = ∑ i ∈ tiles hd hh, window hh (x + move h i) := tsum_eq_sum b
  have a : (∑ i ∈ tiles hd hh, profile hh (x + move h i)) = 1 := by
    simp only [profile, translate, Complex.ofReal_div]
    rw [← Finset.sum_div, ← Complex.ofReal_sum, ← r]
    exact div_self (Complex.ofReal_ne_zero.mpr
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (floor_one hh x))))
  rw [a,mul_one]

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.finite_tiles
#print axioms TargetBilinearContacts.tiles
#print axioms TargetBilinearContacts.patch
#print axioms TargetBilinearContacts.patch_support
#print axioms TargetBilinearContacts.tile_sum
