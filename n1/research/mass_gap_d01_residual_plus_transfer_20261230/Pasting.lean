import LatticeDag.Bounds

/-! Disjoint profiles use the maximum derivative bound in every order. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

def UnitTest (r : ℕ) (f : Test) : Prop :=
  ∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j f ≤ 1

theorem off {f : Test} {x : E4} (hx : x ∉ tsupport f) (n : ℕ) :
    iteratedFDeriv ℝ n f x = 0 := by
  by_contra ne
  exact hx (tsupport_iteratedFDeriv_subset n (subset_closure ne))

theorem union_supp (f g : Test) :
    tsupport (f + g : Test) ⊆ tsupport f ∪ tsupport g := by
  apply closure_minimal _ (isClosed_closure.union isClosed_closure)
  intro x hx
  by_cases hf : f x = 0
  · right
    apply subset_closure
    intro h
    exact hx (by simp [hf, h])
  · exact Or.inl (subset_closure hf)

theorem paste {r : ℕ} {f g : Test} (hf : UnitTest r f) (hg : UnitTest r g)
    (hd : ∀ x ∈ tsupport f, x ∉ tsupport g) : UnitTest r (f+g) := by
  intro j hj
  refine SchwartzMap.seminorm_le_bound ℂ _ _ _ zero_le_one fun x => ?_
  change ‖x‖ ^ 0 * ‖iteratedFDeriv ℝ j (fun x => f x + g x) x‖ ≤ 1
  erw [pow_zero, one_mul, iteratedFDeriv_add_apply' (i := j) (x := x)
    (f := (f : E4 → ℂ)) (g := (g : E4 → ℂ))
    ((f.smooth j).contDiffAt) ((g.smooth j).contDiffAt)]
  by_cases hx : x ∈ tsupport f
  · rw [off (hd x hx), add_zero]
    exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f j x).trans (hf j hj)
  · rw [off hx, zero_add]
    exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ g j x).trans (hg j hj)

theorem paste_support (w : Word) (g : Mark → Test)
    (hg : ∀ p ∈ w, tsupport (g p) ⊆ tsupport p.2)
    {x : E4} (hx : x ∈ tsupport (w.map g).sum) :
    ∃ p ∈ w, x ∈ tsupport p.2 := by
  induction w with
  | nil => simp [tsupport] at hx
  | cons p w ih =>
    rw [List.map_cons, List.sum_cons] at hx
    rcases union_supp _ _ hx with a|b
    · exact ⟨p, by simp, hg p (by simp) a⟩
    · obtain ⟨q,hq,e⟩ := ih (fun q hq => hg q (by simp [hq])) b
      exact ⟨q, by simp [hq], e⟩

theorem paste_unit {w : Word} {ε : ℝ} (hε : 0 < ε) (hw : w.Pairwise (Sep ε))
    (g : Mark → Test) (hg : ∀ p ∈ w, tsupport (g p) ⊆ tsupport p.2)
    {r : ℕ} (hu : ∀ p ∈ w, UnitTest r (g p)) : UnitTest r (w.map g).sum := by
  induction w with
  | nil => simp [UnitTest]
  | cons p w ih =>
    obtain ⟨cross,pair⟩ := List.pairwise_cons.mp hw
    have ht : ∀ q ∈ w, tsupport (g q) ⊆ tsupport q.2 := fun q hq => hg q (by simp [hq])
    rw [List.map_cons, List.sum_cons]
    refine paste (hu p (by simp)) (ih pair ht fun q hq => hu q (by simp [hq])) ?_
    intro x hx hy
    obtain ⟨q,hq,e⟩ := paste_support w g ht hy
    have h := cross q hq x (hg p (by simp) hx) x e
    simpa using hε.trans_le h

#print axioms MassLift.UnitTest
#print axioms MassLift.off
#print axioms MassLift.union_supp
#print axioms MassLift.paste
#print axioms MassLift.paste_support
#print axioms MassLift.paste_unit

end MassLift
end
