import TargetReconstruction.Statements.RotationFromStress

/-!
# The parts of `RotationFromStress`: the flux through a large box and the integration

`BigFlux` moves the flux of the angular current from the points of a word to a large box. `RotationFromInfinitesimal` integrates the infinitesimal rotations. Neither contains an estimate; these are in `Rotation/Rate.lean`.
-/

namespace TargetReconstruction.Rotation
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The infinitesimal rotation in the plane `ρ σ` of the correlation of the fields `u` at `x`: of the points (as `planar`) and of the labels (by `S`). -/
def infinitesimal (G : Points V) (S : Fin 4 → Fin 4 → V → V) (ρ σ : Fin 4) {k : ℕ} (x : Fin k → Space) (u : Fin k → V) : ℂ :=
  ∑ i, ((x i ρ : ℂ) * deriv (fun t : ℝ => G k (Function.update x i (x i + t • EuclideanSpace.single σ 1)) u) 0 -
    (x i σ : ℂ) * deriv (fun t : ℝ => G k (Function.update x i (x i + t • EuclideanSpace.single ρ 1)) u) 0 + G k x (Function.update u i (S ρ σ (u i))))

/-- The numbers `n` of `StressLaws.spin`, summed over the fields. -/
def numbers (G : Points V) (n : Fin 4 → Fin 4 → V → ℂ) (ρ σ : Fin 4) : {k : ℕ} → (Fin k → Space) → (Fin k → V) → ℂ
  | 0, _, _ => 0
  | k+1, x, u => ∑ i : Fin (k+1), n ρ σ (u i) * G k (fun j => x (i.succAbove j)) fun j => u (i.succAbove j)

/-- The angular current about the origin beside the fields `u` at `x`. -/
def angular (G : Points V) (T : Fin 4 → Fin 4 → V) (ρ σ : Fin 4) {k : ℕ} (x : Fin k → Space) (u : Fin k → V) (μ : Fin 4) (p : Space) : ℂ :=
  (p ρ : ℂ) * G (k+1) (Fin.cons p x) (Fin.cons (T μ σ) u) - (p σ : ℂ) * G (k+1) (Fin.cons p x) (Fin.cons (T μ ρ) u)

/-- **F1.** The flux of the angular current out of a box that contains all points is the infinitesimal rotation, up to the numbers. -/
def BigFlux : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ),
    RightAngles o G → StressLaws o G T S n → ∀ ρ σ, ρ ≠ σ → ∀ k (x : Fin k → Space) (u : Fin k → V), Function.Injective x →
      ∀ r > 0, (∀ i μ, |x i μ| < r) → fluxOut (angular G T ρ σ x u) 0 r = infinitesimal G S ρ σ x u + numbers G n ρ σ x u

/-- `Γ` is the group of all lifts of the even changes of signs of the axes, each with its signs. It has 16 elements. -/
def IsSigns (Γ : Finset ((SL2 × SL2) × (Fin 4 → ℝ))) : Prop :=
  ∀ q, q ∈ Γ ↔ (∀ μ, q.2 μ = 1 ∨ q.2 μ = -1) ∧ q.1.1.val ∈ unitaryGroup (Fin 2) ℂ ∧ q.1.2.val ∈ unitaryGroup (Fin 2) ℂ ∧ Turns q.1.1 q.1.2 (Matrix.diagonal q.2)

/-- The part of a word that changes under `Γ` like the plane `ρ σ` (times 16), in the functional `L` of words. -/
def projected (o : Ops V) (Γ : Finset ((SL2 × SL2) × (Fin 4 → ℝ))) (ρ σ : Fin 4) {k : ℕ} (L : (Fin k → Space) → (Fin k → V) → ℂ) (x : Fin k → Space) (u : Fin k → V) : ℂ :=
  ∑ q ∈ Γ, ((q.2 ρ * q.2 σ : ℝ) : ℂ) * L (fun j => WithLp.toLp 2 fun μ => q.2 μ * x j μ) fun j => o.rot q.1 (u j)

/-- **G.** Infinitesimal rotations integrate to all of `SU(2) × SU(2)`. -/
def RotationFromInfinitesimal : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ),
    RightAngles o G → StressLaws o G T S n →
      (∀ ρ σ, ρ ≠ σ → ∀ k (x : Fin k → Space) (u : Fin k → V), Function.Injective x → infinitesimal G S ρ σ x u = 0) → Euclidean o G

end
end TargetReconstruction.Rotation
