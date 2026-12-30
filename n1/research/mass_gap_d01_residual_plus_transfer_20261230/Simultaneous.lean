import MassLift.Regions

/-! One common cutoff sequence and then one common period sequence. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function XuGap.CommonOS
variable {L : Type} [AddCommGroup L] [Module ℂ L] {k : ℕ}

theorem countable_generators {B G : Set L} (hb : B.Countable)
    (hB : Submodule.span ℂ B = ⊤) (hG : Submodule.span ℂ G = ⊤) :
    ∃ A ⊆ G, A.Countable ∧ Submodule.span ℂ A = ⊤ := by
  classical
  letI := hb.to_subtype
  choose t ht hv using fun v : B => Submodule.mem_span_finite_of_mem_span
    (show v.val ∈ Submodule.span ℂ G by rw [hG]; exact Submodule.mem_top)
  let A := ⋃ v : B, (t v : Set L)
  refine ⟨A,Set.iUnion_subset ht,
    Set.countable_iUnion (fun v => (t v).finite_toSet.countable), top_unique ?_⟩
  rw [← hB]
  apply Submodule.span_le.mpr
  intro v h
  exact Submodule.span_mono (R := ℂ) (Set.subset_iUnion _ (⟨v,h⟩ : B)) (hv ⟨v,h⟩)

theorem simultaneous {F H : ArrayOf L} {G B : Set L}
    {U V : Set Point} {R S : Set (Point × Point)}
    (hb : B.Countable) (hB : Submodule.span ℂ B = ⊤) (hG : Submodule.span ℂ G = ⊤)
    (hu : IsOpen U) (hr : IsOpen R) (hv : IsOpen V) (hs : IsOpen S)
    (sf : Separate F) (sh : Separate H)
    (bf : RegionControl F G U R) (bh : RegionControl H G V S)
    {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c) :
    ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧
      Taken F (p ∘ q) (c ∘ e) U R ∧ Taken H (p ∘ q) (c ∘ e) V S := by
  obtain ⟨A,ha,ac,aspan⟩ := countable_generators hb hB hG
  have f : RegionControl F A U R :=
    fun k V h => bf k V (fun j => ha (h j))
  have g : RegionControl H A V S :=
    fun k W h => bh k W (fun j => ha (h j))
  obtain ⟨q,e,hq,he,t⟩ := pick_regions (thinner_separate sf p c) ac aspan hu hr (f.thin hp hc)
  obtain ⟨q',e',hq',he',t'⟩ := pick_regions
    (thinner_separate sh (p ∘ q) (c ∘ e)) ac aspan hv hs (g.thin (hp.comp hq) (hc.comp he))
  exact ⟨q ∘ q', e ∘ e', hq.comp hq', he.comp he', t.thin hq' he', t'⟩

#print axioms MassLift.countable_generators
#print axioms MassLift.simultaneous

end MassLift
end
