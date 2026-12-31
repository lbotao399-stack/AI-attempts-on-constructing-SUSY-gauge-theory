import ChargeLimit.FiniteLists

/-! The order of the two quantifiers is essential. First choose the
entire set of requirements, including the uniform constants. Then solve
each finite sublist simultaneously on one box. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Feasibility
open Physical Ordered Reflection Reconstruction Coordinates Rotation GNS
variable {B : TestFamily} {C : Choice} {S T : Set (Demand B)}

theorem Complete.mono (h : Complete S) (hst : S ⊆ T) : Complete T := by
  refine ⟨fun r => hst (h.scaling r),?_,?_,fun F r => hst (h.reflection F r),?_,?_,
    fun r => (h.vacuum r).mono fun _ => @hst _,
    fun i b r => (h.equations i b r).mono fun _ => @hst _,
    fun r => (h.pair r).mono fun _ => @hst _,h.double.mono fun _ hj r =>
      (hj r).mono fun _ => @hst _⟩
  · intro k l n
    obtain ⟨J,M,hc⟩ := h.panels l n
    exact ⟨J,M,hst hc⟩
  · intro k l
    obtain ⟨J,M,hc⟩ := h.envelope l
    exact ⟨J,M,fun s a r => hst (hc s a r)⟩
  · intro k
    obtain ⟨n,hc⟩ := h.charts k
    exact ⟨n,fun p r => (hc p r).mono fun _ => @hst _⟩
  intro k l
  obtain ⟨M,d,hc⟩ := h.projection l
  refine ⟨M,d,fun u r => ?_⟩
  obtain ⟨n,j,hj⟩ := hc u r
  exact ⟨n,j,hj.mono fun _ => @hst _⟩

theorem lists_iff : Feasible B C ↔ ∃ u : ℕ → Box, Complete (achieved B C u) := by
  classical
  constructor
  · rintro ⟨S,h,hs⟩
    haveI : Nonempty ↥S := ⟨⟨_,h.scaling 0⟩⟩
    obtain ⟨f,hf⟩ := exists_surjective_nat ↥S
    let F (n : ℕ) := (Finset.range n).image (fun i => (f i).val)
    have hh (n : ℕ) : (F n : Set (Demand B)) ⊆ S := by
      intro q hq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
      exact (f i).property
    choose u hu using fun n => hs (F n) (hh n)
    refine ⟨u,h.mono ?_⟩
    intro q hq
    obtain ⟨i,hi⟩ := hf ⟨q,hq⟩
    change ∀ᶠ n in atTop, holds C (u n) q
    filter_upwards [eventually_gt_atTop i] with n hn
    exact hu n q (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hn,congrArg Subtype.val hi⟩)
  rintro ⟨u,h⟩
  refine ⟨_,h,fun F hf => ?_⟩
  have ht : ∀ᶠ m in atTop, ∀ q ∈ F, holds C (u m) q :=
    (eventually_all_finset _).mpr fun _ hq => hf hq
  obtain ⟨n,hn⟩ := ht.exists
  exact ⟨u n,hn⟩

end ChargeLimit.Feasibility
