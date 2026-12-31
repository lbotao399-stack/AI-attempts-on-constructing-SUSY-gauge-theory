import ChargeLimit.TrivialAction
import ChargeLimit.Connected

/-! The normalization in Step 29 is automatically nonzero and unique
as soon as the displayed transformation and the mixed local law hold.
The proof uses just the first nonvanishing test of Interacting. -/
noncomputable section
open Paper Filter
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {z y w w' : ℂ} {c : conserved T z y}

lemma variation_scale (T : QuantumTheory) (w : ℂ) (α : Fin 2) (u : Bool)
    (f : Test) (v x : T.domain) : variation T w α u f v x = w * variation T 1 α u f v x := by
  cases u <;> simp [variation]

theorem forced_normalization (W : IsWightman T) (hi : Connected (kin W))
    (h : BilinearLaw c w)
    (hm : ∀ α β, ClosureLaw (direct c α) (opposite (kin W) c β) (mixedWeight α β)) :
    w ≠ 0 := by
  intro hw
  obtain ⟨g,hg,hn⟩ := hi.witness W
  rw [hw] at h
  exact hn (no_motion W h hm true hg)

theorem nontrivial_variation (W : IsWightman T) (hi : Connected (kin W))
    (h : BilinearLaw c w)
    (hm : ∀ α β, ClosureLaw (direct c α) (opposite (kin W) c β) (mixedWeight α β)) :
    ∃ (α : Fin 2) (f : Test), HasCompactSupport (⇑f) ∧
      ∃ u v, variation T 1 α true f u v ≠ 0 := by
  by_contra! h₀
  have he : BilinearLaw c 0 := by
    intro α b f hf
    filter_upwards [h α b f hf] with n hn
    intro u v
    rw [hn,variation_scale T w,variation_scale T 0]
    cases b
    · simp [variation]
    · rw [h₀ α f hf u v,mul_zero,mul_zero]
  exact forced_normalization W hi he hm rfl

theorem normalization_unique (W : IsWightman T) (hi : Connected (kin W))
    (h : BilinearLaw c w) (h' : BilinearLaw c w')
    (hm : ∀ α β, ClosureLaw (direct c α) (opposite (kin W) c β) (mixedWeight α β)) :
    w = w' := by
  obtain ⟨α,f,hf,u,v,hv⟩ := nontrivial_variation W hi h hm
  obtain ⟨n,hn,hn'⟩ := ((h α true f hf).and (h' α true f hf)).exists
  have he := (hn u v).symm.trans (hn' u v)
  rw [variation_scale T w,variation_scale T w'] at he
  exact mul_right_cancel₀ hv he

end ChargeLimit.Physical
