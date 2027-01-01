import TargetLabelMotion.Choice
import TargetReconstruction.Statements.OneInputs

/-! Filling the original limit object. The map j and all its target operations are determined. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
  {π : X.R →ₗ[ℂ] V}

def atLimit {W : Word X.R → ℂ} (h : IsBare X mix ι)
    {d : Fin 4 → V →ₗ[ℂ] V} {δ : Fin 2 → V →ₗ[ℂ] V} {z y w : ℂ}
    {R : Fin 4 → V} {n : Fin 4 → Fin 4 → V → ℂ}
    (onto : Function.Surjective π)
    (hr : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A,B) • r) = o.rot (A,B) (π r))
    (hs : ∀ r, π (X.θ • r) = o.star (π r)) (a : oneMatrix X π o)
    (faithful : ∀ u, π (X.b u) = 0 → X.b u = 0)
    {W' : Word V → ℂ}
    (limit : ∀ u : Word X.R, Disjoined u → W' (u.map fun e => (π e.1, e.2)) = W u)
    {M : Submodule ℂ V} (finite : FiniteDimensional ℂ M)
    (approximated : Approximated W' M)
    (momentum : MomentumOn W' M)
    (algebra : AlgebraOn W' M d δ (fun α => o.adjointVariation (δ α)))
    (variation : LowerVariation o W' M (read X π) d δ z y R n)
    (laws : LowerLaws W' M (read X π) d δ z y w)
    (flux : UpperFluxLaws o (pointsOf W') (read X π) δ z y)
    (interaction : ShortDistance o (pointsOf W') (read X π)) : LimitData X W where
  V := V
  o := o
  o' := targetOps
  j := read X π
  d := d
  δ := δ
  z := z
  y := y
  w := w
  R := R
  n := n
  π := π
  onto := onto
  kernel := kernel h hr hs
  rot := hr
  star := hs
  label := read_equation X π
  faithful := fun u e => faithful u ((read_equation X π u).trans e)
  W' := W'
  limit := limit
  M := M
  finite := finite
  approximated := approximated
  momentum := momentum
  algebra := algebra
  variation := variation
  laws := laws
  labels := recover h forTarget hr hs (read_equation X π) (ordered h (read_equation X π) a)
  flux := flux
  interaction := interaction

/-- Conversely, every old object for a bare array already passes the test
with exactly its own group action and quotient map. -/
theorem necessary {W : Word X.R → ℂ} (h : IsBare X mix ι) (D : LimitData X W) :
    D.j = read X D.π ∧ oneMatrix X D.π D.o :=
  ⟨unique_read D.label, (exactly h D.rot D.star).2 ⟨D.j, D.o', D.label, D.labels⟩⟩

end
end TargetLabelMotion

#print axioms TargetLabelMotion.atLimit
#print axioms TargetLabelMotion.necessary
