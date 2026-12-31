import PairedWords.StrictLeft

/-! A neighborhood in all slots, with no restriction that the reflected and unreflected perturbations agree. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}

theorem near_neg (h : Conventions D) (hp : Strict tr i μ δ D.G p)
    (e : NearList δ (reflW D.θ μ p) u) :
    ∃ p', Strict tr i μ (δ/2) D.G p' ∧ reflW D.θ μ p' = u := by
  have hu : ∀ r ∈ u, r.1 ∈ D.G := by
    apply near_labels e
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hr)
    exact theta_closed h _ (hp.1 s hs)
  refine ⟨reflW D.θ μ u,⟨?_,refl_box D (near_inside e (refl_box D hp.2.1)),?_,
    refl_sep D (near_sep e (refl_sep D hp.2.2.2))⟩,reflW_reflW
      (fun r hr => h.theta_theta μ _ (hu r hr))⟩
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hr)
    exact theta_closed h _ (hu s hs)
  · intro r hr x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hr)
    obtain ⟨z,hz,he⟩ := near_mem e hs
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
    have hl : ∀ t ∈ tsupport (reflM D.θ μ y).2, δ ≤ -1 * t μ := by
      intro t ht
      simpa only [flip_apply,if_pos rfl,neg_one_mul] using hp.2.2.1 y hy _ (reflT_supp ht)
    simpa [flip_apply] using near_axis (he.2 (reflT_supp hx)) (-1) (Or.inr rfl) hl

theorem near_pair (h : Conventions D) (hp : Strict tr i μ δ D.G p) (hq : Strict tr i μ δ D.G q)
    (e : NearList δ (doubled D μ p q) w) :
    ∃ p' q', Strict tr i μ (δ/2) D.G p' ∧ Strict tr i μ (δ/2) D.G q' ∧ w = doubled D μ p' q' := by
  obtain ⟨s,t,rfl,hs,ht⟩ := near_split e
  obtain ⟨p',hu,rfl⟩ := near_neg h hp hs
  exact ⟨p',t,hu,near_pos hq ht,rfl⟩

#print axioms PairedWords.near_neg
#print axioms PairedWords.near_pair

end PairedWords
end
