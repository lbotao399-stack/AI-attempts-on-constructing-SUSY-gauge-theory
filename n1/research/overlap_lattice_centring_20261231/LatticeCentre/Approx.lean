import LatticeCentre.Net

/-! Approximation in the original seminorms with one extra derivative.
All representatives retain the given compact support. -/

noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set GoT LatticeGap LatticeDag LatticeDag.BoundsSplit

namespace LatticeCentre

theorem off_support {F : Type} [Zero F] {f : E4 → F} {x : E4} (h : x ∉ tsupport f) : f x = 0 :=
  Classical.byContradiction fun hn => h (subset_tsupport f hn)

theorem sub_support {K : Set E4} {f g : Test} (hf : tsupport f ⊆ K) (hg : tsupport g ⊆ K) :
    tsupport (f - g : Test) ⊆ K := by
  refine subset_trans (closure_mono (t := tsupport f ∪ tsupport g) ?_) ?_
  · intro x hx
    by_contra h
    rw [Set.mem_union, not_or] at h
    apply hx
    change f x - g x = 0
    rw [off_support h.1, off_support h.2, sub_zero]
  · rw [((isClosed_tsupport f).union (isClosed_tsupport g)).closure_eq]
    exact union_subset hf hg

theorem close {K : Set E4} {r : ℕ} {f g : Test} {ε : ℝ} (hε : 0 < ε)
    (hf : tsupport f ⊆ K) (hg : tsupport g ⊆ K)
    (h : ∀ x ∈ K, dist (jet r f x) (jet r g x) ≤ ε) : small r (f - g) ε := by
  intro j hj
  refine SchwartzMap.seminorm_le_bound ℂ 0 j _ hε.le fun x => ?_
  rw [pow_zero, one_mul]
  by_cases hx : x ∈ K
  · have b := h x hx
    rw [dist_eq_norm] at b
    have p := (pi_norm_le_iff_of_nonneg hε.le).mp b ⟨j, Nat.lt_succ_of_le hj⟩
    change ‖iteratedFDeriv ℝ j ((f : E4 → ℂ) - (g : E4 → ℂ)) x‖ ≤ ε
    rw [iteratedFDeriv_sub_apply (f.smooth j).contDiffAt (g.smooth j).contDiffAt]
    exact p
  · have q : x ∉ tsupport (iteratedFDeriv ℝ j (f - g : Test)) :=
      fun u => hx (sub_support hf hg (tsupport_iteratedFDeriv_subset j u))
    rw [off_support q, norm_zero]
    exact hε.le

theorem net (K : Set E4) (hK : IsCompact K) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set Test, B.Finite ∧ (∀ g ∈ B, tsupport g ⊆ K ∧ small (r + 1) g 1) ∧
    ∀ f : Test, tsupport f ⊆ K → small (r + 1) f 1 → ∃ g ∈ B, small r (f - g) ε := by
  letI := jets_proper r
  let A := {f : Test | tsupport f ⊆ K ∧ small (r + 1) f 1}
  obtain ⟨B, sub, fin, app⟩ := sampled K hK (jet r) A
    (fun _ hf => jet_bound hf.2) (fun _ hf => jet_lip hf.2) hε
  refine ⟨B, fin, fun _ h => sub h, fun f hf b => ?_⟩
  obtain ⟨g, hg, q⟩ := app f ⟨hf, b⟩
  exact ⟨g, hg, close hε hf (sub hg).1 q⟩

end LatticeCentre

#print axioms LatticeCentre.off_support
#print axioms LatticeCentre.sub_support
#print axioms LatticeCentre.close
#print axioms LatticeCentre.net
