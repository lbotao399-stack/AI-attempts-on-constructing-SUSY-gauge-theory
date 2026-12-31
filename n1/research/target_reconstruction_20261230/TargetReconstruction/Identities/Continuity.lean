import TargetReconstruction.Statements.Identities

namespace TargetReconstruction.SectorIdentity
open Filter Paper Topology
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {X : Type} [TopologicalSpace X]

/-- Finite suprema of Schwartz seminorms are continuous, as in lattice_gap_dag_20261229/LatticeDag/SectorNodes.lean. -/
private theorem continuous_sup (s : Finset (ℕ × ℕ)) :
    Continuous fun f : Test => s.sup (schwartzSeminormFamily ℂ Space ℂ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : Test => (0 : ℝ))
  | insert i s _ ih =>
    simp only [Finset.sup_insert, Seminorm.sup_apply]
    exact ((schwartz_withSeminorms ℂ Space ℂ).continuous_seminorm i).max ih

/-- The linearity clause implies subtraction in the test function. -/
private theorem field_sub (h : Wightman o T) (v : V) (f g : Test) (ψ : T.domain) :
    T.field v (f - g) ψ = T.field v f ψ - T.field v g ψ := by
  simpa only [neg_one_smul, ← sub_eq_neg_add] using h.linear v (-1) g f ψ

/-- The energy estimate propagates continuity when both the smearing and the input vector vary. -/
private theorem continuous_field (h : Wightman o T) (v : V) (f : X → Test)
    (ψ : X → T.domain) (L M : T.domain →ₗ[ℂ] T.domain) (q : Test → ℝ)
    (hq : Continuous q) (h0 : q 0 = 0)
    (hb : ∀ g ξ, ‖L (T.field v g ξ)‖ ≤ q g * ‖M ξ‖)
    (hf : Continuous f) (hψ : Continuous fun x => M (ψ x)) :
    Continuous fun x => L (T.field v (f x) (ψ x)) := by
  refine continuous_iff_continuousAt.mpr fun y => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hc : Continuous fun x =>
      q (f x - f y) * ‖M (ψ x)‖ + q (f y) * ‖M (ψ x) - M (ψ y)‖ :=
    ((hq.comp (hf.sub continuous_const)).mul hψ.norm).add
      (continuous_const.mul (hψ.sub continuous_const).norm)
  have ht : Tendsto (fun x =>
      q (f x - f y) * ‖M (ψ x)‖ + q (f y) * ‖M (ψ x) - M (ψ y)‖) (𝓝 y) (𝓝 0) := by
    simpa [h0] using hc.tendsto y
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) ht
  have he : L (T.field v (f x) (ψ x)) - L (T.field v (f y) (ψ y)) =
      L (T.field v (f x - f y) (ψ x)) + L (T.field v (f y) (ψ x - ψ y)) := by
    rw [field_sub h, map_sub, map_sub, map_sub]
    abel
  rw [he, ← map_sub M]
  exact (norm_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))

/-- Any finite word with continuously varying smearings is norm continuous on a fixed vector. -/
theorem continuous_word (h : Wightman o T) (hr : Regular T) (ψ : T.domain)
    {m : ℕ} (v : Fin m → V) (f : Fin m → X → Test) (hf : ∀ j, Continuous (f j)) :
    Continuous fun x => T.word (List.ofFn fun j => (v j, f j x)) ψ := by
  obtain ⟨E, -, hb, -⟩ := hr.bounds
  suffices ∀ k : ℕ, Continuous fun x => (E^k) (T.word (List.ofFn fun j => (v j, f j x)) ψ) by
    simpa using this 0
  induction m with
  | zero =>
    intro k
    simp only [List.ofFn_zero]
    exact continuous_const
  | succ m ih =>
    intro k
    obtain ⟨N, hN⟩ := hb (v 0)
    obtain ⟨C, s, hs⟩ := hN k
    simp only [List.ofFn_succ]
    exact continuous_field h (v 0) (f 0)
      (fun x => T.word (List.ofFn fun j : Fin m => (v j.succ, f j.succ x)) ψ)
      (E^k) (E^(k+N)) (fun g => C * s.sup (schwartzSeminormFamily ℂ Space ℂ) g)
      (continuous_const.mul (continuous_sup s)) (by simp) hs (hf 0)
      (ih (fun j => v j.succ) (fun j => f j.succ) (fun j => hf j.succ) (k+N))

end
end TargetReconstruction.SectorIdentity
