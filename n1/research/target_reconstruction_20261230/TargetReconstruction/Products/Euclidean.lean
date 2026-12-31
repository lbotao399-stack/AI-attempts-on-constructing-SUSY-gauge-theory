import TargetReconstruction.PeriodicInputs
import TargetReconstruction.PointsFromWords
import TargetReconstruction.WordInputs
import TargetReconstruction.RightInputs
import TargetReconstruction.CurrentInputs

/-! `Euclidean` for the limit functions, without `LatticeLimit`: from the periodic laws, the limit of the words, and the laws of the labels.

These are the steps of `rootFromWords`, taken before `LatticeLimit` is formed. No bound that is uniform in the period is used. -/

namespace TargetReconstruction.Products
open Paper
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem euclidean {o : Ops V} {o' : Ops (Field → ℂ)} {j : (Field → ℂ) →ₗ[ℂ] V} {d : Fin 4 → V →ₗ[ℂ] V} {δ : Fin 2 → V →ₗ[ℂ] V} {z y w : ℂ}
    {R : Fin 4 → V} {n : Fin 4 → Fin 4 → V → ℂ} {p : ℕ → ℝ} {C : ℕ → Word V → ℂ} {W : Word V → ℂ}
    (P : PeriodicLaws o p C) (L : WordLaws W C) (v : VariationLaws o (pointsOf W) j d δ z y R n) (t : TargetLabels o o' j)
    (l : LabelLaws (pointsOf W) j d δ (fun α => o.adjointVariation (δ α)) z y w) (f : UpperFluxLaws o (pointsOf W) j δ z y) :
    Euclidean o (pointsOf W) := by
  have q := labelsFromPeriods V o o' j d δ z y w _ R n p C P (L.toSmooth pointsFromWords P) v t l f
  have right := rightAnglesFromPeriods V o _ p C P q
  have stress := stressFromCurrent V o o' j d δ z y w _ R _ n right t l f (v.toCurrent generatorOfRot)
  have flux := Cone.rightUpperVacuum V o o' _ j d δ _ z y w right t l f
  exact rotationFromStress V o _ _ _ n right (coneFromFlux V o o' j d δ z y w _ right t l flux).1 stress

end
end TargetReconstruction.Products
