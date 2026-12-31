import TargetReconstruction.FluxInputs.LatticeLocal

namespace TargetReconstruction.Flux.Lattice
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {Ω : T.domain} {J : V} {D : V →ₗ[ℂ] V}

variable {g : Test} {A : ℝ}

omit [AddCommGroup V] [Module ℂ V] in
/-- The energy estimate at order zero gives a bound linear in the local majorant. -/
theorem field_bound (R : Regular T) (Ω : T.domain) (v : V)
    (sg : HasCompactSupport g) (ha : 1 ≤ A) (bg : ∀ x ∈ tsupport g, ‖x‖ ≤ A) :
    ∃ (B : ℝ) (n : ℕ), ∀ k ≥ n, 1 ≤ k → ∀ {c : X → ℝ} (hc : ContDiff ℝ ∞ c)
      {q : Z → ℝ}, Bound c q A k → ∀ m,
      ‖(T.field v (piece sg hc m) Ω : T.H)‖ ≤ B * q m := by
  obtain ⟨E, -, b, -⟩ := R.bounds
  obtain ⟨N, hN⟩ := b v
  obtain ⟨C, s, hs⟩ := hN 0
  let L := ∑ p ∈ s, |cost g p|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨|C| * L * A * ‖((E^N) Ω : T.H)‖, s.sup Prod.snd, ?_⟩
  intro k hn hk c hc q h m
  have hq := h.nonneg (zero_le_one.trans ha) hk m
  have hA := zero_le_one.trans ha
  have d : s.sup (schwartzSeminormFamily ℂ Space ℂ) (piece sg hc m) ≤ L * (q m * A) := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun p hp => ?_
    refine (piece_semi sg hc h ha hk bg m p ((Finset.le_sup hp).trans hn)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun p => |cost g p|) (fun _ _ => abs_nonneg _) hp)
  have e := hs (piece sg hc m) Ω
  rw [pow_zero, Module.End.one_apply, zero_add] at e
  refine e.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul (le_abs_self C) d (apply_nonneg _ _) (abs_nonneg _)) (norm_nonneg _)).trans_eq ?_)
  ring

/-- The two field bounds control the size of the remainder on each cell. -/
theorem piece_bound (R : Regular T) (o : Ops V) (Ω : T.domain) (J : V)
    (sg : HasCompactSupport g) (ha : 1 ≤ A) (bg : ∀ x ∈ tsupport g, ‖x‖ ≤ A) :
    ∃ (B : ℝ) (k : ℕ), 0 ≤ B ∧ 1 ≤ k ∧ ∀ {c : X → ℝ} (hc : ContDiff ℝ ∞ c)
      {q : Z → ℝ}, Bound c q A k → ∀ m, size o T Ω J (piece sg hc m) ≤ B * q m ^ 2 := by
  obtain ⟨b,n,h⟩ := field_bound R Ω J sg ha bg
  obtain ⟨d,l,e⟩ := field_bound R Ω (o.star J) sg ha bg
  let k := max n l + 1
  have hk : 1 ≤ k := by unfold k; omega
  refine ⟨b^2+d^2,k,by positivity,hk,?_⟩
  intro c hc q hq m
  have h1 := h k (by unfold k; omega) hk hc hq m
  have h2 := e k (by unfold k; omega) hk hc hq m
  rw [size, add_mul, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 _) (pow_le_pow_left₀ (norm_nonneg _) h2 _)

end
end TargetReconstruction.Flux.Lattice

