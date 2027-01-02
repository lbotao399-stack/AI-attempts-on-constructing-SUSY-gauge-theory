import WordContinuity
import CollisionJet

/-! Compactly supported word vectors are cyclic and a joint momentum
core under the target Wightman axioms. -/
namespace Paper
open Filter Occupied Occupied.Excision
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

theorem compact_schwartz_approx (f : 𝓢(Space,ℂ)) :
    ∃ g : ℝ → 𝓢(Space,ℂ), (∀ t, HasCompactSupport (g t)) ∧ Tendsto g atTop (𝓝 f) := by
  let B : Empty → Space →L[ℝ] Space := fun i => i.elim
  let g (t : ℝ) := restrictTest B (max t 1) (le_max_right _ _) f
  refine ⟨g,fun t => (collisionWindow_compact B _).of_isClosed_subset (isClosed_tsupport _)
    (restrict_support B _ _ _), (schwartz_withSeminorms ℂ Space ℂ).tendsto_nhds g f |>.mpr ?_⟩
  rintro ⟨w,m⟩ ε hε
  obtain ⟨H,_,h⟩ := restrict_error B (fun i => i.elim) m w 1
  have hl : Tendsto (fun t : ℝ => H * jetSize (w+(m+1)) (m+1) f / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hl.eventually (gt_mem_nhds hε), eventually_ge_atTop (1:ℝ)] with t ht ht'
  rw [← map_neg_eq_map,neg_sub]
  refine lt_of_le_of_lt (Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℂ Space ℂ)
    (Finset.mem_Iic.mpr (le_refl (w,m)))) ?_
  change jetSize w m (f - g t) < ε
  refine lt_of_le_of_lt (h f (fun _ hy => (hy (fun i => i.elim)).elim) (max t 1)
    (le_max_right _ _)) ?_
  simpa only [max_eq_left ht',pow_one] using ht

namespace IsWightman
variable (hw : IsWightman T)
include hw

theorem compact_word_dense {Ω : T.domain} (hΩ : (Ω:T.H) = T.vacuum) :
    Dense (↑((T.compactWordDomain Ω).map T.domain.subtype) : Set T.H) := by
  let M := ((T.compactWordDomain Ω).map T.domain.subtype).topologicalClosure
  have hc : IsClosed (M : Set T.H) := Submodule.isClosed_topologicalClosure _
  have hwc (u w : List (Field × 𝓢(Space,ℂ))) (hw' : ∀ p ∈ w, HasCompactSupport p.2) :
      (T.word w (T.word u Ω):T.H) ∈ M := by
    induction u generalizing w with
    | nil =>
      exact Submodule.le_topologicalClosure _ ⟨T.word w Ω,Submodule.subset_span ⟨w,hw',rfl⟩,rfl⟩
    | cons p u ih =>
      obtain ⟨l,f⟩ := p
      obtain ⟨g,hg,ht⟩ := compact_schwartz_approx f
      refine hc.mem_of_tendsto ((hw.word_slot_continuous w l (T.word u Ω)).tendsto f
        |>.comp ht) (Eventually.of_forall fun t => ?_)
      have he : T.word (w ++ [(l,g t)]) (T.word u Ω) =
          T.word w (T.field l (g t) (T.word u Ω)) := by
        simp [QuantumTheory.word,List.foldr_append]
      have hi := ih (w ++ [(l,g t)]) (by
        intro p hp
        rcases List.mem_append.mp hp with h|h
        · exact hw' p h
        · obtain rfl := List.mem_singleton.mp h
          exact hg _)
      rw [he] at hi
      exact hi
  have hs : Submodule.span ℂ {ψ : T.H | ∃ w, ψ = T.word w ⟨T.vacuum,hw.vacuum_mem⟩} ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    rw [show (⟨T.vacuum,hw.vacuum_mem⟩:T.domain) = Ω from Subtype.ext hΩ.symm]
    exact hwc w [] (by simp)
  intro v
  exact closure_minimal (show _ ⊆ (M : Set T.H) from hs) hc (hw.cyclic v)

theorem compact_momentum_core {Ω : T.domain} (hΩ : (Ω:T.H) = T.vacuum) (x : T.domain) :
    ∃ f : ℕ → T.domain, (∀ n, f n ∈ T.compactWordDomain Ω) ∧
      Tendsto (fun n => (f n:T.H)) atTop (𝓝 (x:T.H)) ∧
      ∀ μ, Tendsto (fun n => T.momentum μ (f n)) atTop (𝓝 (T.momentum μ x)) :=
  hw.momentum_core _ (hw.compact_word_dense hΩ) (hw.compact_word_motion hΩ) x

theorem compact_charge_core {Ω : T.domain} (hΩ : (Ω:T.H) = T.vacuum)
    {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H}
    (ha : ∀ α (x y : T.domain), ⟪Qstar α x,(y:T.H)⟫_ℂ = ⟪(x:T.H),Q α y⟫_ℂ)
    (hm : ∀ α β (ψ χ : T.domain), ψ ∈ T.compactWordDomain Ω → χ ∈ T.compactWordDomain Ω →
      ⟪Qstar α ψ, Qstar β χ⟫_ℂ + ⟪Q β ψ, Q α χ⟫_ℂ =
        2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ) :
    ChargeCore Q Qstar (T.compactWordDomain Ω : Set T.domain) :=
  hw.charge_core_of_mixed _ (hw.compact_word_dense hΩ) (hw.compact_word_motion hΩ) ha hm

end IsWightman
end
end Paper
