import WardInterpolation.Finite

/-!
# From estimates on generators to one raw action

A basis at each input weight is sufficient. The bases do not have to be
nested. The section is fixed on the joint observed image, so all the output
labels are compatible across weights and currents.
-/

noncomputable section

open Filter Module
open scoped Topology

namespace WardInterpolation

variable {L I K : Type*} [AddCommGroup L] [Module ℂ L]
  (A : Observations L I) (J : K → Current L I)

/-- A scale-dependent sufficient estimate, useful when the rate is
different for each probe. Neither the coefficient nor the onset is
required to be uniform across the probe type. -/
theorem test_of_decay {D : Submodule ℂ L} {S : Finset I} {j : Current L I} {x : L}
    {B : Type*} (l : Filter B) [l.NeBot] (y : B → L) (hy : ∀ᶠ q in l, y q ∈ D)
    (err : I → B → ℝ) (decay : ∀ p ∈ S, Tendsto (err p) l (𝓝 0))
    (bound : ∀ p ∈ S, ∀ᶠ q in l, ∃ c : ℂ, ∀ᶠ d in tailFilter,
      ‖j.anchor p x d - c‖ ≤ err p q ∧
      ‖j.flux p x d - (A.insert p (y q) d + c * A.word p d)‖ ≤ err p q) :
    TestOn A j D x S := by
  intro ε hε
  have small : ∀ᶠ q in l, ∀ p ∈ S, err p q < ε ∧
      ∃ c : ℂ, ∀ᶠ d in tailFilter,
        ‖j.anchor p x d - c‖ ≤ err p q ∧
        ‖j.flux p x d - (A.insert p (y q) d + c * A.word p d)‖ ≤ err p q := by
    rw [eventually_all_finset]
    exact fun p hp => ((decay p hp).eventually (gt_mem_nhds hε)).and (bound p hp)
  obtain ⟨q, hq, h⟩ := (hy.and small).exists
  refine ⟨y q, hq, fun p hp => ?_⟩
  obtain ⟨he, c, hc⟩ := h p hp
  exact ⟨c, hc.mono fun _ hd => ⟨hd.1.trans_lt he, hd.2.trans_lt he⟩⟩

/-- Tests of a spanning family yield a common raw linear variation.
The input filtration need not have a globally chosen basis. -/
theorem reconstruct (D : ℕ → Submodule ℂ L) [∀ n, FiniteDimensional ℂ (D n)]
    (mono : Monotone D) (exhaust : ∀ x, ∃ n, x ∈ D n)
    (G : ℕ → Set L) (spans : ∀ k, D k ≤ Submodule.span ℂ (G k))
    (test : ∀ α k, ∀ x ∈ G k, ∀ S : Finset I, S.card ≤ budget A (D (k + 1)) →
      TestOn A (J α) (D (k + 1)) x S) :
    ∃ δ : K → Module.End ℂ L,
      (∀ α x, observe A (δ α x) = correct A (J α) x) ∧
      (∀ α k, ∀ x ∈ D k, δ α x ∈ D (k + 1)) ∧
      ∀ α β x y, correct A (J α) x = correct A (J β) y → δ α x = δ β y := by
  apply common_lift D mono exhaust (observe A) (fun α => correct A (J α))
  intro α k
  change D k ≤ ((D (k + 1)).map (observe A)).comap (correct A (J α))
  apply (spans k).trans
  apply Submodule.span_le.mpr
  intro x hx
  exact (finite_iff A (J α) x).mp (test α k x hx)

/-- A ready-made finite generating set. It is independent of both the
current and the error estimates. -/
theorem finite_generators (D : ℕ → Submodule ℂ L) [∀ n, FiniteDimensional ℂ (D n)] :
    ∃ G : ℕ → Finset L, ∀ k, Submodule.span ℂ (G k : Set L) = D k := by
  classical
  have fg (k) : (D k).FG :=
    Module.Finite.iff_fg.mp inferInstance
  exact ⟨fun k => (fg k).choose, fun k => (fg k).choose_spec⟩

end WardInterpolation
end
