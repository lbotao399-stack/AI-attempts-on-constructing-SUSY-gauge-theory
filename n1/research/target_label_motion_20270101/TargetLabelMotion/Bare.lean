import TargetReconstruction.Bare.Angle
import TargetReconstruction.Bare.Labels
import TargetReconstruction.Statements.OpenInputs

/-! Exact consequences of the bare action and the timed label equation. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)}
  {j : (Field → ℂ) →ₗ[ℂ] V} {π : X.R →ₗ[ℂ] V}

theorem kernel (h : IsBare X mix ι)
    (hr : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A,B) • r) = o.rot (A,B) (π r))
    (hs : ∀ r, π (X.θ • r) = o.star (π r)) :
    ∀ (g : X.E) r, π r = 0 → π (g • r) = 0 := by
  intro g r hπ
  obtain ⟨A,B,ab,rfl | rfl⟩ := h.group g
  · rw [hr A B ab, hπ, map_zero]
  · rw [mul_smul, hs, hr A B ab, hπ, map_zero, map_zero]

theorem untimed (v : Field → ℂ) : ∃ u, timed LinearMap.id u = v := by
  refine ⟨fun l => v l / timeFactor l, ?_⟩
  funext l
  change timeFactor l * (v l / timeFactor l) = v l
  have h : timeFactor l ≠ 0 := by
    cases l with
    | bilinear => exact one_ne_zero
    | strength => simp only [timeFactor]; split_ifs <;> simp
  exact mul_div_cancel₀ _ h

theorem adjoint (h : IsBare X mix ι) (t : ForTarget o')
    (hs : ∀ r, π (X.θ • r) = o.star (π r)) (hl : ∀ u, π (X.b u) = timed j u) :
    ∀ v, j (o'.star v) = o.star (j v) := by
  intro v
  obtain ⟨u,rfl⟩ := untimed v
  rw [← (labelsAgree o' t).2 u]
  change timed j (labelAdjoint u) = o.star (timed j u)
  rw [← hl, ← hl, ← h.adjoint_target, hs]

theorem discrete (h : IsBare X mix ι) (t : ForTarget o')
    (hr : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A,B) • r) = o.rot (A,B) (π r))
    (hl : ∀ u, π (X.b u) = timed j u) :
    ∀ A B : SL2, RightAngle A B → ∀ v, j (o'.rot (A,B) v) = o.rot (A,B) (j v) := by
  intro A B ab v
  obtain ⟨M,e,_⟩ := angleMatrix A B ab
  obtain ⟨u,rfl⟩ := untimed v
  rw [← (labelsAgree o' t).1 A B M ab e u]
  change timed j (labelTurn A B M u) = o.rot (A,B) (timed j u)
  rw [← hl, ← hl, ← h.turn_target A B M ab e, hr A B ab]

end
end TargetLabelMotion

#print axioms TargetLabelMotion.kernel
#print axioms TargetLabelMotion.untimed
#print axioms TargetLabelMotion.adjoint
#print axioms TargetLabelMotion.discrete
