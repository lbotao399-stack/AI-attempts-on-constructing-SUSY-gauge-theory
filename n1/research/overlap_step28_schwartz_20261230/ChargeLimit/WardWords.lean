import ChargeLimit.WardInsertion
import ChargeLimit.Sweep

/-! An operator-free Ward system for a single list of scalar moments.
The endomorphisms below act only on finite formal linear combinations
of words. In particular no unknown domain or charge is an input.
The sign on the outer commutator is reversed in both terms. -/
noncomputable section
open Paper Complex
namespace ChargeLimit.GNS.Ward
open Physical

def current (z y : ℂ) (μ α : Fin 4) (f : Test) : End :=
  ∑ ρ, ∑ σ, ∑ β, (z • (diracGamma ρ * diracGamma σ * diracGamma μ) +
    y • (diracGamma μ * diracGamma ρ * diracGamma σ)) α β • prepend (.strength ρ σ β) f

def currentAdj (z y : ℂ) (μ α : Fin 4) (f : Test) : End :=
  ∑ ρ, ∑ σ, ∑ β, star ((z • (diracGamma ρ * diracGamma σ * diracGamma μ) +
    y • (diracGamma μ * diracGamma ρ * diracGamma σ)) α β) • reverseField (.strength ρ σ β) f

def left (z y : ℂ) (α : Fin 2) (i : ℕ) : End :=
  current z y 3 (Fin.castAdd 2 α) (standard i)

def right (z y : ℂ) (α : Fin 2) (i : ℕ) : End :=
  currentAdj z y 3 (Fin.castAdd 2 α) (standard i)

def response (w : ℂ) (α : Fin 2) (b : Bool) (f : Test) : End :=
  if b then w • ∑ ρ, ∑ σ, ∑ β, (diracGamma ρ * diracGamma σ) (Fin.castAdd 2 α) β •
    prepend (.strength ρ σ β) f else 0

def momentum (k : Fin 4 → ℂ) (l : Paper.Field) (f : Test) : End :=
  ∑ μ, (k μ * I) • prepend l (partialTest f μ)

def bracket (J K : ℕ → End) (n : ℕ) (l : Paper.Field) (f : Test) : End :=
  twice J K (innerIndex n) (outerIndex n) (prepend l f) (sign (parity l))

def equation (z y w : ℂ) (n : ℕ) (f : Test) : Slot → End
  | .div α => ∑ μ, current z y μ α (partialTest f μ)
  | .single α b => δ (left z y α (innerIndex n)) (prepend (.bilinear b) f) 1 - response w α b f
  | .mixed α β l => bracket (left z y α) (right z y β) n l f - momentum (mixedWeight α β) l f
  | .pure α β l => bracket (left z y α) (left z y β) n l f

def clock (z y : ℂ) : End :=
  ∑ α : Fin 2,
    let A := currentAdj z y 3 (Fin.castAdd 2 α) (Cells.tile standard)
    A * left z y α 11 + left z y α 11 * A

def vacuumTest (m : Word → ℂ) (z y : ℂ) : ℝ :=
  (readSum m (clock z y (ket []))).re

structure Tests (m : Word → ℂ) (z y w : ℂ) : Prop where
  nonzero : w ≠ 0
  vacuum : vacuumTest m z y = 0
  equations : ∀ (n : ℕ) (f : Test), f ∈ supported n →
    ∀ (s : Slot) (v : Word), CompactWord v →
      square m (equation z y w n f s (ket v)) = 0

end ChargeLimit.GNS.Ward
