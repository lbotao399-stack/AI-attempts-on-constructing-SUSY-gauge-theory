import ChargeLimit.ScreenRaise

/-! Exact length set of the Ward squares on the vacuum. In particular there is no five-field cross term. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Physical GNS
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}

def allows (n : ℕ) : Prop := n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6

def admissible (v : Formal) : Prop :=
  ∀ a ∈ v.support, ∀ b ∈ v.support, allows (a.length + b.length)

variable {u v : Formal} {k n : ℕ}

lemma uniform (hu : u ∈ grade k) (h : allows (k+k)) : admissible u := by
  intro a ha b hb
  rw [length hu ha,length hu hb]
  exact h

lemma lengths (hu : u ∈ grade k) (hv : v ∈ grade n) (a : Word) (ha : a ∈ (u-v).support) :
    a.length = k ∨ a.length = n := by
  by_cases hx : a ∈ u.support
  · exact .inl (length hu hx)
  apply Or.inr
  apply length hv
  by_contra h
  rw [Finsupp.mem_support_iff,Finsupp.sub_apply,Finsupp.notMem_support_iff.mp hx,
    Finsupp.notMem_support_iff.mp h,sub_self] at ha
  exact ha rfl

lemma mixed (hu : u ∈ grade k) (hv : v ∈ grade 1) (hk : k = 2 ∨ k = 3) :
    admissible (u-v) := by
  intro a ha b hb
  have h₁ := lengths hu hv a ha
  have h₂ := lengths hu hv b hb
  unfold allows
  omega

lemma Raises.empty {A : GNS.End} (ha : Raises k A) : A (ket []) ∈ grade k := by
  simpa only [List.length_nil,zero_add] using ha (of_ket [])

theorem supported (z y w : ℂ) (n : ℕ) (f : Test) (s : Physical.Slot) :
    admissible (Ward.equation z y w n f s (ket [])) := by
  cases s with
  | div α =>
    have h : Raises 1 (Ward.equation z y w n f (.div α)) :=
      raises_sum fun μ => current z y μ α (partialTest f μ)
    exact uniform h.empty (.inl rfl)
  | single α b =>
    rw [Ward.equation,LinearMap.sub_apply]
    have h := (left z y α (innerIndex n)).bracket (raises_prepend (.bilinear b) f) 1
    exact mixed h.empty (response w α b f).empty (.inl rfl)
  | mixed α β l =>
    rw [Ward.equation,LinearMap.sub_apply]
    have h := twice (left z y α) (right z y β) n l f
    exact mixed h.empty (momentum (mixedWeight α β) l f).empty (.inr rfl)
  | pure α β l =>
    exact uniform (twice (left z y α) (left z y β) n l f).empty (.inr (.inr (.inr rfl)))

end ChargeLimit.Screen
