import ChargeLimit.CompactSpectrum
import ChargeLimit.ScalarForms

/-! A finite localization argument for compact test functions.
The excision retains the original closed support, which allows
the same lemma to be used in two successive slots. -/
noncomputable section
open Paper Set Metric Filter
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered Tubes
variable {f : Test} {F : Test → ℂ}

lemma local_cut {x : X} {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ (g : Test) (V : Set X), tsupport g ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, g y = 1 := by
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.mem_iff.mp hu
  let b : ContDiffBump x := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let g : Test := (b.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨g,ball x (δ/2),?_,isOpen_ball,mem_ball_self (half_pos hδ),?_⟩
  · refine Subset.trans (closure_minimal ?_ isClosed_closedBall) hd
    intro y hy
    rw [mem_closedBall]
    refine le_of_not_gt fun h => hy ?_
    change (b y:ℂ) = 0
    rw [b.zero_of_le_dist h.le,Complex.ofReal_zero]
  intro y hy
  change (b y:ℂ) = 1
  rw [b.one_of_mem_closedBall (ball_subset_closedBall hy),Complex.ofReal_one]

lemma excise {ι : Type*} (f : Test) (L : Test →L[ℂ] ℂ) (g : ι → Test)
    (h : ∀ i, ∀ u : Test, tsupport u ⊆ tsupport f → tsupport u ⊆ tsupport (g i) → L u = 0)
    (s : Finset ι) :
    ∃ v : Test, L v = L f ∧ (∀ x, f x = 0 → v x = 0) ∧
      ∀ i ∈ s, ∀ x, g i x = 1 → v x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨f,rfl,fun _ hz => hz,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨v,he,hz,hs⟩ := ih
    let u : Test := multiplier (ContinuousLinearMap.id ℝ X) (g i) v
    have hu (x : X) : u x = g i x * v x := mult_apply _ _ _ _
    refine ⟨v-u,?_,?_,?_⟩
    · rw [map_sub,h i u,sub_zero,he]
      · exact closure_mono fun x hx h0 => hx (by rw [hu,hz x h0,mul_zero])
      exact closure_mono fun x hx h0 => hx (by rw [hu,h0,zero_mul])
    · intro x hx
      rw [sub_apply,hu,hz x hx,mul_zero,sub_zero]
    intro j hj x hx
    rw [sub_apply,hu]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [hx,one_mul,sub_self]
    rw [hs j hj x hx,mul_zero,sub_zero]

theorem local_tests (hf : HasCompactSupport (⇑f)) (hl : IsForm F)
    (h : ∀ x ∈ tsupport f, ∃ U ∈ 𝓝 x, ∀ u : Test, tsupport u ⊆ tsupport f →
      tsupport u ⊆ U → F u = 0) : F f = 0 := by
  obtain ⟨L,rfl⟩ := hl
  let I := ↥(tsupport f)
  choose U hU he using fun x : I => h x x.property
  choose g V hg ho hv hp using fun x : I => local_cut (hU x)
  obtain ⟨s,hs⟩ := hf.isCompact.elim_finite_subcover V ho fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,hv ⟨x,hx⟩⟩
  obtain ⟨v,hv',h0,h1⟩ := excise f L g
    (fun i u hu h' => he i u hu (h'.trans (hg i))) s
  have hn : v = 0 := by
    ext1 x
    by_cases hx : x ∈ tsupport f
    · obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hs hx)
      exact h1 i hi x (hp i x hi')
    exact h0 _ (image_eq_zero_of_notMem_tsupport hx)
  rw [← hv',hn,map_zero]

end ChargeLimit.Rotation
