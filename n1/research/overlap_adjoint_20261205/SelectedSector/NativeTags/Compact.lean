import NativeTags.Unique

/-! Compact projection makes the chosen minimizer continuous on any parameter space where it is uniquely fixed in a closed slice. No choice outside this parameter space is used. -/
namespace XuGap.NativeTags
noncomputable section
open scoped BigOperators

variable {X H : Type} [TopologicalSpace X] [TopologicalSpace H] [CompactSpace H]
    (s : Set H) (F : X → H → ℝ)

theorem minimize (hs : IsClosed s) (hf : Continuous (Function.uncurry F))
    (f : X → H) (mem : ∀ x, f x ∈ s)
    (hm : ∀ x h, F x (f x) ≤ F x h)
    (uniq : ∀ x h, h ∈ s → F x h ≤ F x (f x) → h = f x) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro B hb
  let T : Set (X × H) := Prod.snd ⁻¹' (s ∩ B) ∩ ⋂ h : H, {z | F z.1 z.2 ≤ F z.1 h}
  have t : IsClosed T := by
    refine ((hs.inter hb).preimage continuous_snd).inter (isClosed_iInter fun h => ?_)
    exact isClosed_le hf (hf.comp (continuous_fst.prodMk (continuous_const (y:=h))))
  have e : f ⁻¹' B = Prod.fst '' T := by
    ext x
    constructor
    · intro b
      exact ⟨(x,f x),⟨⟨mem x,b⟩,Set.mem_iInter.mpr (hm x)⟩,rfl⟩
    · rintro ⟨⟨z,h⟩,⟨⟨h₀,h₁⟩,p⟩,rfl⟩
      have a := uniq z h h₀ (Set.mem_iInter.mp p (f z))
      change f z ∈ B
      rw [← a]
      exact h₁
  rw [e]
  exact isClosedMap_fst_of_compactSpace T t

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.minimize
