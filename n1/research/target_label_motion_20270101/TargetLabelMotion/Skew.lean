import TargetLabelMotion.Bare

/-! The time factors on a swapped pair agree. No use of faithfulness. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)}
  {j : (Field → ℂ) →ₗ[ℂ] V} {π : X.R →ₗ[ℂ] V}

def symmetric (u : Field → ℂ) : Prop :=
  (∀ r, u (.bilinear r) = 0) ∧ ∀ ρ σ α, u (.strength ρ σ α) = u (.strength σ ρ α)

theorem direct (h : IsBare X mix ι) (u : Field → ℂ) :
    X.b u = 0 ↔ symmetric u := by
  simpa only [symmetric, map_zero, add_zero, and_true] using h.direct u 0

theorem symmetric_time (u : Field → ℂ) : symmetric (timed LinearMap.id u) ↔ symmetric u := by
  have swap (ρ σ α : Fin 4) :
      timeFactor (.strength ρ σ α) = timeFactor (.strength σ ρ α) := mul_comm _ _
  have ne (l : Field) : timeFactor l ≠ 0 := by
    cases l with
    | bilinear => exact one_ne_zero
    | strength => simp only [timeFactor]; split_ifs <;> simp
  have e (l : Field) : timed LinearMap.id u l = timeFactor l * u l := rfl
  unfold symmetric
  refine and_congr ?_ (forall_congr' fun ρ => forall_congr' fun σ => forall_congr' fun α => ?_)
  · simp only [e, timeFactor, one_mul]
  · rw [e, e, swap ρ σ, mul_right_inj' (ne _)]

theorem kills (h : IsBare X mix ι) (hl : ∀ u, π (X.b u) = timed j u)
    (v : Field → ℂ) (hv : symmetric v) : j v = 0 := by
  obtain ⟨u,rfl⟩ := untimed v
  change timed j u = 0
  rw [← hl, (direct h u).2 ((symmetric_time u).1 hv), map_zero]

theorem antisymmetric (h : IsBare X mix ι) (hl : ∀ u, π (X.b u) = timed j u) :
    ∀ ρ σ α, j (unit (.strength ρ σ α)) = -j (unit (.strength σ ρ α)) := by
  intro ρ σ α
  rw [eq_neg_iff_add_eq_zero, ← map_add]
  apply kills h hl
  constructor
  · intro r
    simp [unit]
  · intro μ ν β
    simp only [unit, Pi.add_apply, Pi.single_apply, Field.strength.injEq]
    rw [add_comm]
    congr 1 <;> split_ifs <;> first | rfl | grind

theorem faithful_iff (h : IsBare X mix ι) (hl : ∀ u, π (X.b u) = timed j u) :
    (∀ u, timed j u = 0 → X.b u = 0) ↔ ∀ v, j v = 0 ↔ symmetric v := by
  constructor
  · intro f v
    refine ⟨?_, kills h hl v⟩
    obtain ⟨u,rfl⟩ := untimed v
    exact fun hv => (symmetric_time u).2 ((direct h u).1 (f u hv))
  · exact fun k u hu => (direct h u).2 ((symmetric_time u).1 ((k _).1 hu))

end
end TargetLabelMotion

#print axioms TargetLabelMotion.direct
#print axioms TargetLabelMotion.symmetric_time
#print axioms TargetLabelMotion.kills
#print axioms TargetLabelMotion.antisymmetric
#print axioms TargetLabelMotion.faithful_iff
