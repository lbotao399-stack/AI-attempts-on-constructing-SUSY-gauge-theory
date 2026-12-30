import XuGap.ShellTransform

/-!
# The quotient by errors with two simultaneous estimates

Only the energy interval up to 1/8 is needed for the inverse.
The cutoff is independent of relative transfer and of the test.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : ℝ → H →L[ℂ] H} {Ω : H} {S a b : ℝ}
    {X Y : ℝ → ℝ → H →L[ℂ] H}

theorem ShellEstimate.const_smul (h : ShellEstimate P Ω S a b X) (c : ℂ) :
    ShellEstimate P Ω S a b (c • X) := by
  have k := h.scale (c := 0) (d := 0) (norm_nonneg c) (fun _ _ => c)
    (fun _ _ _ _ _ _ => by simp)
  rw [add_zero,add_zero] at k
  exact k

theorem shell_zero : ShellEstimate P Ω S a b 0 := by
  exact ⟨⟨0,le_rfl,by simp⟩,fun _ _ _ => by simp⟩

def shellErrors (P : ℝ → H →L[ℂ] H) (Ω : H) (S a b : ℝ) :
    Submodule ℂ (ℝ → ℝ → H →L[ℂ] H) where
  carrier := {X | ShellEstimate P Ω S a b X}
  zero_mem' := shell_zero
  add_mem' := fun hx hy => ShellEstimate.add hx hy
  smul_mem' := fun c _ hx => ShellEstimate.const_smul hx c

def lowShell : (ℝ → ℝ → H →L[ℂ] H) →ₗ[ℂ] (ℝ → ℝ → H →L[ℂ] H) where
  toFun B E s := if E ≤ 1/8 then B E s else 0
  map_add' := by
    intro B C
    funext E s
    by_cases h : E ≤ 1/8 <;> simp only [h,if_true,if_false,Pi.add_apply,
      add_zero]
  map_smul' := by
    intro c B
    funext E s
    by_cases h : E ≤ 1/8 <;> simp only [h,if_true,if_false,Pi.smul_apply,
      RingHom.id_apply,smul_zero]

theorem lowShell_apply (X : ℝ → ℝ → H →L[ℂ] H) (E s : ℝ) :
    lowShell X E s = if E ≤ 1/8 then X E s else 0 := rfl

theorem ShellEstimate.low (h : ShellEstimate P Ω S a b X) :
    ShellEstimate P Ω S a b (lowShell X) := by
  obtain ⟨C,hc,hb⟩ := h.bound
  refine ⟨⟨C,hc,fun E he hu s hs ht => ?_⟩,fun s hs ht => ?_⟩
  · rw [lowShell_apply]
    split
    · exact hb E he hu s hs ht
    rw [norm_zero]
    positivity
  refine (h.strict s hs ht).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with E he
  rw [lowShell_apply,if_pos (le_of_lt he)]

theorem lowShell_congr (h : ShellEstimate P Ω S a b (lowShell X))
    (e : ∀ E : ℝ, 0 < E → E ≤ 1/8 → ∀ s : ℝ, 0 < s → s ≤ S → X E s = Y E s) :
    ShellEstimate P Ω S a b (lowShell Y) := by
  apply h.congr
  intro E he _ s hs ht
  rw [lowShell_apply,lowShell_apply]
  by_cases hu : E ≤ 1/8
  · rw [if_pos hu,if_pos hu,e E he hu s hs ht]
  rw [if_neg hu,if_neg hu]

abbrev ShellQuotient (P : ℝ → H →L[ℂ] H) (Ω : H) (S a b : ℝ) :=
  (ℝ → ℝ → H →L[ℂ] H) ⧸ shellErrors P Ω S a b

def shellClass (P : ℝ → H →L[ℂ] H) (Ω : H) (S a b : ℝ) :
    (ℝ → ℝ → H →L[ℂ] H) →ₗ[ℂ] ShellQuotient P Ω S a b :=
  (shellErrors P Ω S a b).mkQ.comp lowShell

theorem shellClass_eq :
    shellClass P Ω S a b X = shellClass P Ω S a b Y ↔
      ShellEstimate P Ω S a b (lowShell (X-Y)) := by
  rw [map_sub]
  exact Submodule.Quotient.eq (shellErrors P Ω S a b)

end XuGap
