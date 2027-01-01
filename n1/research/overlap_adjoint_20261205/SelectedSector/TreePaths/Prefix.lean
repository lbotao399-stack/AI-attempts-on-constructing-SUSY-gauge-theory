import TreePaths.Partial

/-! Every partial traversal is the traversal for its own displacement, with each absolute coordinate bounded by the corresponding target coordinate. -/
namespace XuGap.TreePaths
noncomputable section
open scoped BigOperators

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
open ActualNativeFaceSelectorBall851 (Index)
open List
variable {i j : Fin 4} {v w : Index} {a : List (Fin 4)} {p q : List Step}

theorem inside (ha : a.Nodup) (h : p <+: traverse a v) :
    ∃ w : Index, traverse a w = p ∧ ∀ j, |w j| ≤ |v j| := by
  induction a generalizing p with
  | nil =>
    have e : p = [] := by simpa [traverse] using h
    exact ⟨v,e.symm,fun _ => le_rfl⟩
  | cons i a ih =>
    obtain ⟨hi,hn⟩ := nodup_cons.mp ha
    rw [step] at h
    rcases either h with h|⟨t,ht,rfl⟩
    · obtain ⟨u,hu,le⟩ := single h
      let f : Index := fun j => if j = i then u else 0
      have e : traverse a f = [] := by
        refine (agree (w:=fun _ => 0) (fun j hj => ?_)).trans (zero _)
        exact if_neg (by rintro rfl; exact hi hj)
      refine ⟨f,by simp [step,e,show f i = u from if_pos rfl,hu],fun j => ?_⟩
      by_cases b : j = i
      · subst j
        simpa [f] using le
      · simp [f,b]
    obtain ⟨w,e,le⟩ := ih hn ht
    let f : Index := fun j => if j = i then v i else w j
    have eq : traverse a f = t := by
      refine (agree (w:=w) (fun j hj => ?_)).trans e
      exact if_neg (by rintro rfl; exact hi hj)
    refine ⟨f,by rw [step,show f i = v i from if_pos rfl,eq],fun j => ?_⟩
    by_cases b : j = i
    · simp [f,b]
    · simpa [f,b] using le j

theorem prefix_net (τ : Equiv.Perm (Fin 4)) (h : p <+: traverse (ofFn τ) v) :
    traverse (ofFn τ) (signedNet p) = p ∧ ∀ i, |signedNet p i| ≤ |v i| := by
  obtain ⟨w,rfl,le⟩ := inside (nodup_ofFn.mpr τ.injective) h
  rw [net]
  exact ⟨rfl,le⟩

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.inside
#print axioms XuGap.TreePaths.prefix_net
