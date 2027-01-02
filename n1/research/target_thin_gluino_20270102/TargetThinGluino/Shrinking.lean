import TargetThinGluino.Replace

/-! The physical radius of the differentiated row may shrink arbitrarily slowly. The cost of the fixed spectator radius is separate. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open Filter Topology
variable {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {v : X.R} {β' : ℕ → ℕ → ℝ} {t : ℕ → ℕ}
def shrinks (p : ℕ → ℝ) (K : ℕ → ℕ → ℕ+) (m : ℕ) (t : ℕ → ℕ) : Prop :=
  Tendsto (fun n => p m / K m n * (t n : ℝ)) atTop (𝓝 0)

theorem fixed_shrinks (r : ℕ) (p : ℕ → ℝ)
    (hn : Tendsto (fun n => (K m n : ℝ)) atTop atTop) :
    shrinks p K m (fun _ => r) := by
  have a : Tendsto (fun n => p m / K m n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  simpa only [shrinks, zero_mul] using a.mul_const (r:ℝ)

theorem clear_eventually (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hn : Tendsto (fun n => (K m n : ℝ)) atTop atTop) (ht : shrinks p K m t) :
    ∀ᶠ n in atTop, 2 * (p m / K m n) * (t n + (r:ℝ)) < δ := by
  unfold shrinks at ht
  have hr := fixed_shrinks r p hn
  unfold shrinks at hr
  have hh := (ht.add hr).const_mul 2
  simp only [add_zero, mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hδ)] with n he
  simpa only [mul_add, mul_assoc] using he

theorem replace_eventually {l w : Word X.R} {f : Test} {B : ∀ n, SiteRead (K m n)}
    (hc : IsCutoff c) (hd : 0 < p m) (hn : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (aX : IsBare X F ι) (h : localSpan F)
    (hs : Separate (p m) (l ++ (v,f) :: w)) (ht : shrinks p K m t)
    (he : ∀ᶠ n in atTop, sameClass (β' m n) c (t n) (X.Φ m n v) (B n)) :
    ∀ᶠ n in atTop, X.value c β' m n (l ++ (v,f) :: w) =
      expectation (β' m n) c (inContext X m n l w f (B n)) := by
  obtain ⟨δ,hδ,hsep⟩ := hs
  obtain ⟨r,hr⟩ := word_reach aX h (l ++ w)
  filter_upwards [he, clear_eventually r hδ hn ht] with n h₁ h₂
  exact original_replace hc hd hsep hr h₂ h₁

end
end TargetThinGluino

#print axioms TargetThinGluino.shrinks
#print axioms TargetThinGluino.fixed_shrinks
#print axioms TargetThinGluino.clear_eventually
#print axioms TargetThinGluino.replace_eventually
