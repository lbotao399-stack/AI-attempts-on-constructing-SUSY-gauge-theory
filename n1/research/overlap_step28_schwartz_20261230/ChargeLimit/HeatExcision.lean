import ChargeLimit.HeatHalfSpace

/-! Compact tests supported off one cut cone are covered by finitely
many separating half-spaces. Multiplication by each local cutoff
does not enlarge support at the other cuts. -/
noncomputable section
open Paper Complex Filter MeasureTheory Set FourierTransform
open scoped Topology SchwartzMap FourierTransform InnerProductSpace
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {H : ComplexPoints k → ℂ} {N : ℕ} {C : ℝ} {z : ComplexPoints k}
  {F : Functional k} {φ : 𝓢(Bundle k,ℂ)}

open Metric
variable {n : ℕ}

lemma local_separator (hn : n ≠ 0) {p : X} (hp : p ∉ allowed n) :
    ∃ (v : X) (g : Test) (U : Set X), weakFuture v ∧
      (∀ x ∈ tsupport g, ⟪v,x⟫_ℝ < 0) ∧ IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, g x = 1 := by
  obtain ⟨v,hv,he⟩ := separate hn hp
  have ho : IsOpen {x : X | ⟪v,x⟫_ℝ < 0} :=
    isOpen_lt (continuous_const.inner continuous_id) continuous_const
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds he)
  let b : ContDiffBump p := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let g : Test := (b.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨v,g,ball p (δ/2),hv,?_,isOpen_ball,mem_ball_self (half_pos hδ),?_⟩
  · have ht : tsupport g ⊆ closedBall p δ := by
      apply closure_minimal _ isClosed_closedBall
      intro x hx
      by_contra h
      exact hx ((congrArg ofReal (b.zero_of_le_dist
        (not_le.mp (mt mem_closedBall.mpr h)).le)).trans ofReal_zero)
    exact fun _ hx => hd (ht hx)
  · intro x hx
    exact (congrArg ofReal (b.one_of_mem_closedBall (ball_subset_closedBall hx))).trans ofReal_one

lemma mult_support (K : Bundle k →L[ℝ] X) (g : Test) (φ : 𝓢(Bundle k,ℂ)) :
    tsupport (multiplier K g φ) ⊆ tsupport φ ∩ K ⁻¹' tsupport g := by
  apply closure_minimal _ ((isClosed_tsupport _).inter ((isClosed_tsupport _).preimage K.continuous))
  intro x hx
  rw [Function.mem_support,mult_apply] at hx
  exact ⟨subset_tsupport _ (right_ne_zero_of_mul hx),
    subset_tsupport _ (left_ne_zero_of_mul hx)⟩

lemma excise {ι : Type*} (K : Bundle k →L[ℝ] X) (g : ι → Test)
    (hg : ∀ i, ∀ ψ : 𝓢(Bundle k,ℂ), HasCompactSupport (⇑ψ) → F (multiplier K (g i) ψ) = 0)
    (hφ : HasCompactSupport (⇑φ)) (s : Finset ι) :
    ∃ ψ : 𝓢(Bundle k,ℂ), F ψ = F φ ∧ (∀ ξ, φ ξ = 0 → ψ ξ = 0) ∧
      ∀ i ∈ s, ∀ ξ, g i (K ξ) = 1 → ψ ξ = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨φ,rfl,fun _ hz => hz,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨ψ,he,hz,hs⟩ := ih
    have hc : HasCompactSupport (⇑ψ) := hφ.of_isClosed_subset (isClosed_tsupport _)
      (closure_mono (fun ξ hx he => hx (hz ξ he)))
    refine ⟨ψ - multiplier K (g i) ψ,?_,?_,?_⟩
    · rw [map_sub,hg i ψ hc,sub_zero,he]
    · intro ξ hx
      simp only [sub_apply,mult_apply,hz _ hx,mul_zero,sub_zero]
    · intro j hj ξ hx
      rw [sub_apply,mult_apply]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [hx,one_mul,sub_self]
      · rw [hs j hj ξ hx,mul_zero,sub_zero]

theorem Boundary.off_cone (hf : Boundary H F) (h : Bound H N C) (hn : n ≠ 0)
    (hφ : HasCompactSupport (⇑φ)) (hz : ∀ ξ ∈ tsupport φ, tailSum k n ξ ∉ allowed n) :
    F φ = 0 := by
  let K := tailSum k n
  let J := ↥(tsupport φ)
  choose v g U hv hg ho hu hp using fun x : J => local_separator hn (hz x x.property)
  obtain ⟨s,hs⟩ := hφ.isCompact.elim_finite_subcover (fun i => K ⁻¹' U i)
    (fun i => (ho i).preimage K.continuous) fun x hx =>
      mem_iUnion.mpr ⟨⟨x,hx⟩,hu ⟨x,hx⟩⟩
  have hm (i : J) (ψ : 𝓢(Bundle k,ℂ)) (hc : HasCompactSupport (⇑ψ)) :
      F (multiplier K (g i) ψ) = 0 := by
    have ht := mult_support K (g i) ψ
    exact hf.halfSpace h n (hv i)
      (hc.of_isClosed_subset (isClosed_tsupport _) (ht.trans inter_subset_left))
      (fun _ hx => hg i _ (ht hx).2)
  obtain ⟨ψ,he,h0,h1⟩ := excise K g hm hφ s
  have hh : ψ = 0 := by
    ext x
    by_cases hx : x ∈ tsupport φ
    · obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hs hx)
      exact h1 i hi x (hp i _ hi')
    · exact h0 _ (image_eq_zero_of_notMem_tsupport hx)
  rw [← he,hh,map_zero]

end ChargeLimit.Heat
