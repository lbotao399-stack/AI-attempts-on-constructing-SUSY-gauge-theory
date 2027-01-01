import TargetLabelMotion.Components

/-! The map into the quotient is forced, including the complex time factors. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)}
  {j : (Field → ℂ) →ₗ[ℂ] V} {π : X.R →ₗ[ℂ] V}

def removeTime : (Field → ℂ) →ₗ[ℂ] (Field → ℂ) :=
  LinearMap.pi fun l => (timeFactor l)⁻¹ • LinearMap.proj l

def read (X : RawArray p N Z) (π : X.R →ₗ[ℂ] V) : (Field → ℂ) →ₗ[ℂ] V :=
  π ∘ₗ X.b ∘ₗ removeTime

theorem read_equation (X : RawArray p N Z) (π : X.R →ₗ[ℂ] V) :
    ∀ u, π (X.b u) = timed (read X π) u := by
  intro u
  have e : removeTime (timed LinearMap.id u) = u := by
    funext l
    have h : timeFactor l ≠ 0 := by
      cases l with
      | bilinear => exact one_ne_zero
      | strength => simp only [timeFactor]; split_ifs <;> simp
    change (timeFactor l)⁻¹ * (timeFactor l * u l) = u l
    exact inv_mul_cancel_left₀ h _
  change π (X.b u) = π (X.b (removeTime (timed LinearMap.id u)))
  rw [e]

theorem unique_read (hl : ∀ u, π (X.b u) = timed j u) : j = read X π := by
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := untimed v
  exact (hl u).symm.trans (read_equation X π u)

/-- Use the same raw array for all 26 identities. -/
def oneMatrix (X : RawArray p N Z) (π : X.R →ₗ[ℂ] V) (o : Ops V) : Prop :=
  ∀ l, oriented l → π (X.b (removeTime (covariance (upper 1) l))) =
    o.rot (upper 1,upper 1) (π (X.b (removeTime (unit l))))

theorem exactly (h : IsBare X mix ι)
    (hr : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A,B) • r) = o.rot (A,B) (π r))
    (hs : ∀ r, π (X.θ • r) = o.star (π r)) :
    oneMatrix X π o ↔ ∃ j o', (∀ u, π (X.b u) = timed j u) ∧ TargetLabels o o' j := by
  have e := read_equation X π
  constructor
  · intro a
    obtain ⟨u,b⟩ := (criterion h hr hs e).1 (ordered h e a)
    exact ⟨_,u,e,b⟩
  · rintro ⟨j,u,hl,b⟩
    rw [unique_read hl] at b
    exact fun l _ => test_of_labels b l

end
end TargetLabelMotion

#print axioms TargetLabelMotion.read_equation
#print axioms TargetLabelMotion.unique_read
#print axioms TargetLabelMotion.exactly
