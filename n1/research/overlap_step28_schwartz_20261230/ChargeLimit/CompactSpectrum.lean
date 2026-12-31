import ChargeLimit.SpectralMultiplier

/-! From one multiplier per cut to support in the intersection. A
finite subcover suffices for compact frequency tests. -/
noncomputable section
open Paper Set Metric Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Tubes

variable {k : ℕ}

def jointCone (k : ℕ) : Set (Bundle k) :=
  {ξ | ∀ n, tailSum k n ξ ∈ allowed n}

lemma cone_closed (k : ℕ) : IsClosed (jointCone k) := by
  rw [show jointCone k = ⋂ n, tailSum k n ⁻¹' allowed n from by ext; simp [jointCone]]
  exact isClosed_iInter fun n => (allowed_closed n).preimage (tailSum k n).continuous

lemma separating {ξ : Bundle k} (h : ξ ∉ jointCone k) :
    ∃ (n : ℕ) (g : Test) (U : Set (Bundle k)), (∀ x ∈ allowed n, g x = 0) ∧
      IsOpen U ∧ ξ ∈ U ∧ ∀ y ∈ U, g (tailSum k n y) = 1 := by
  obtain ⟨n,hn⟩ := not_forall.mp h
  let p := tailSum k n ξ
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ((allowed_closed n).isOpen_compl.mem_nhds hn)
  let b : ContDiffBump p := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let g : Test := (b.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨n,g,tailSum k n ⁻¹' ball p (δ/2),?_,isOpen_ball.preimage (tailSum k n).continuous,
    mem_ball_self (half_pos hδ),?_⟩
  · intro x hx
    change (b x:ℂ) = 0
    rw [b.zero_of_le_dist (le_of_not_gt (fun he => hd (mem_ball.mpr he) hx)),Complex.ofReal_zero]
  · intro y hy
    change (b (tailSum k n y):ℂ) = 1
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hy),Complex.ofReal_one]

variable {F : Functional k}

lemma Restricted.excise (h : Restricted F) {ι : Type*} (n : ι → ℕ) (g : ι → Test)
    (hg : ∀ i, ∀ x ∈ allowed (n i), g i x = 0)
    (φ : 𝓢(Bundle k,ℂ)) (s : Finset ι) :
    ∃ ψ : 𝓢(Bundle k,ℂ), F ψ = F φ ∧ (∀ ξ, φ ξ = 0 → ψ ξ = 0) ∧
      ∀ i ∈ s, ∀ ξ, g i (tailSum k (n i) ξ) = 1 → ψ ξ = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨φ,rfl,fun _ hz => hz,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨ψ,he,hz,hs⟩ := ih
    refine ⟨ψ - multiplier (tailSum k (n i)) (g i) ψ,?_,?_,?_⟩
    · rw [map_sub,h _ _ (hg i),sub_zero,he]
    · intro ξ hx
      simp only [sub_apply,mult_apply,hz _ hx,mul_zero,sub_zero]
    · intro j hj ξ hx
      rw [sub_apply,mult_apply]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [hx,one_mul,sub_self]
      · rw [hs j hj ξ hx,mul_zero,sub_zero]

theorem Restricted.compact (h : Restricted F) (φ : 𝓢(Bundle k,ℂ))
    (hc : HasCompactSupport (⇑φ)) (hz : ∀ ξ ∈ tsupport φ, ξ ∉ jointCone k) :
    F φ = 0 := by
  let I := ↥(tsupport φ)
  choose n g U hg ho hu hp using fun x : I => separating (hz x x.property)
  obtain ⟨s,hs⟩ := hc.isCompact.elim_finite_subcover U ho fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,hu ⟨x,hx⟩⟩
  obtain ⟨ψ,he,h0,h1⟩ := h.excise n g hg φ s
  have hn : ψ = 0 := by
    ext x
    by_cases hx : x ∈ tsupport φ
    · obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hs hx)
      exact h1 i hi x (hp i x hi')
    · exact h0 _ (image_eq_zero_of_notMem_tsupport hx)
  rw [← he,hn,map_zero]

end ChargeLimit.Tubes
