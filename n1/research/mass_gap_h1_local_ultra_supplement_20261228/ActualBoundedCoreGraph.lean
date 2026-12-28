/- Independent Lean4.19 trust-zero pinned checkout EXIT0, no warnings, only permitted logic axioms Dec28. -/
import XuGap.GradedNet
noncomputable section
open Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {D : Submodule ℂ H}

omit [CompleteSpace H] in
theorem CoreField.rel_bounded (F : CoreField D) (d : Dense (D : Set H))
    (L : H →L[ℂ] H) (hL : ∀ x : D, L x = (F.act x : H))
    {x y : H} (hxy : (F.closure d).Rel x y) : y = L x := by
  have he := WithLp.prod_continuous_equiv 2 H H
  have hcl : IsClosed {w : GraphSpace H | w.snd = L w.fst} :=
    isClosed_eq he.snd (L.continuous.comp he.fst)
  have hs : (LinearMap.range F.embed : Set (GraphSpace H)) ⊆
      {w : GraphSpace H | w.snd = L w.fst} := by
    rintro _ ⟨v,rfl⟩
    exact (hL v).symm
  exact closure_minimal hs hcl hxy

theorem CoreField.observed_singleton_of_bounded (F : CoreField D)
    (d : Dense (D : Set H)) (L : H →L[ℂ] H)
    (hL : ∀ x : D, L x = (F.act x : H)) : Observed d {F} L := by
  intro U hU x
  have h : ∀ v : D, L (U v) = U (L v) := by
    intro v
    have hxy := (hU F (by simp)).1 _ _ (F.closure_act d v)
    have hh := F.rel_bounded d L hL hxy
    rw [← hL v] at hh
    exact hh.symm
  have hc : IsClosed {v : H | L (U v) = U (L v)} :=
    isClosed_eq (L.continuous.comp U.continuous) (U.continuous.comp L.continuous)
  exact closure_minimal (fun v hv => h ⟨v,hv⟩) hc (d x)
#print axioms XuGap.CoreField.rel_bounded
#print axioms XuGap.CoreField.observed_singleton_of_bounded
end XuGap
