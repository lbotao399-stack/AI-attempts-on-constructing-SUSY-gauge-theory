import TargetLabelMotion.Generate
import TargetLabelMotion.Skew

/-! One Lorentz matrix on the literal Paper.Field labels, in the original bare-array variables. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)}
  {j : (Field → ℂ) →ₗ[ℂ] V} {π : X.R →ₗ[ℂ] V}

def shearTest (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) : Prop :=
  ∀ l, j (covariance (upper 1) l) = o.rot (upper 1,upper 1) (j (unit l))

theorem respects_of_test (t : ForTarget o') (a : shearTest o j) :
    respects o o' j (upper 1,upper 1) := by
  intro v
  rw [BareLabels.basis_sum v]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro l _
  rw [t.rot _ _ test_lorentz l]
  exact congrArg (v l • ·) (a l)

theorem test_of_labels (e : TargetLabels o o' j) : shearTest o j := by
  intro l
  change j (fun m => covariance (upper 1) l m) = _
  rw [← e.target.rot _ _ test_lorentz l, e.rot]

theorem recover (h : IsBare X mix ι) (t : ForTarget o')
    (hr : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A,B) • r) = o.rot (A,B) (π r))
    (hs : ∀ r, π (X.θ • r) = o.star (π r)) (hl : ∀ u, π (X.b u) = timed j u)
    (a : shearTest o j) : TargetLabels o o' j := by
  have e := discrete h t hr hl
  exact ⟨t, adjoint h t hs hl, generate (e _ _ angle_diagonal) (e _ _ angle_weyl)
    (respects_of_test t a), antisymmetric h hl⟩

theorem criterion (h : IsBare X mix ι)
    (hr : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A,B) • r) = o.rot (A,B) (π r))
    (hs : ∀ r, π (X.θ • r) = o.star (π r)) (hl : ∀ u, π (X.b u) = timed j u) :
    shearTest o j ↔ ∃ o', TargetLabels o o' j :=
  ⟨fun a => ⟨targetOps, recover h forTarget hr hs hl a⟩,
    fun ⟨_,e⟩ => test_of_labels e⟩

end
end TargetLabelMotion

#print axioms TargetLabelMotion.respects_of_test
#print axioms TargetLabelMotion.test_of_labels
#print axioms TargetLabelMotion.recover
#print axioms TargetLabelMotion.criterion
