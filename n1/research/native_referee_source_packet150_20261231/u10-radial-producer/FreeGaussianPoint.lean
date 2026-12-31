import RadialRawExpansion
import LatticeDag.FieldNodes

/-! Actual old free two-point kernels and finite normal-Wick point
moments. This produces numbers directly from finite raw words. The
descent to Label, distributional Axioms, and Fock positivity are
subsequent obligations, not fields asserted here. -/
noncomputable section
open scoped BigOperators
open LatticeGap LatticeDag LatticeDag.FieldNodes
open XuGap.ActualFiniteSU2OverlapU01
namespace LinearJets
namespace RadialGaussian

abbrev Directions := List (Fin 4)

def κ : ℂ := (Real.pi : ℂ) ^ (-2 : ℤ)

def normSq (x : R4) : ℝ := ∑ μ, x μ * x μ

def scalar (x : R4) : ℂ := κ / (normSq x : ℂ)

def partial (μ : Fin 4) (f : R4 → ℂ) : R4 → ℂ :=
  fun x => fderiv ℝ f x (Pi.single μ 1)

def partials (ds : Directions) (f : R4 → ℂ) : R4 → ℂ :=
  ds.foldr partial f

def δ (i j : Fin 4) : ℂ := if i = j then 1 else 0

/-- Original free kernel ⟨F_{ρσ}(x) F_{τυ}(0)⟩;
the opposite-position derivative supplies the outer minus sign. -/
def curvatureKernel (ρ σ τ υ : Fin 4) (x : R4) : ℂ :=
  -(δ σ υ * partial ρ (partial τ scalar) x -
    δ σ τ * partial ρ (partial υ scalar) x -
    δ ρ υ * partial σ (partial τ scalar) x +
    δ ρ τ * partial σ (partial υ scalar) x)

/-- Literal inverse of old C=diag(−ε,+ε), not target C. -/
def oldCinv : Fin 4 → Fin 4 → ℂ :=
  ![![0,1,0,0],![-1,0,0,0],![0,0,0,-1],![0,0,1,0]]

/-- Original PhysicalCharges (1), field order XXᵀ. -/
def spinorKernel (α β : Fin 4) (x : R4) : ℂ :=
  -κ * (∑ μ, ∑ γ, (x μ : ℂ) * gammaSpin μ α γ * oldCinv γ β) /
    (normSq x : ℂ)^2

/-- Pair of literal ordinary derivative letters (never two covariant
letters before radial expansion). Derivatives on the second position
contribute (-1)^|es| exactly. -/
def pairKernel (p q : Factor) (x : R4) : ℂ :=
  match p,q with
  | (.curv ds ρ σ,a),(.curv es τ υ,b) =>
      if a = b then (-1 : ℂ)^es.length *
        partials (ds++es) (curvatureKernel ρ σ τ υ) x else 0
  | (.gluino ds α,a),(.gluino es β,b) =>
      if a = b then (-1 : ℂ)^es.length *
        partials (ds++es) (spinorKernel α β) x else 0
  | _,_ => 0

def isOdd : Factor → Bool
  | (.curv _ _ _,_) => false
  | (.gluino _ _,_) => true

structure Tagged (k : ℕ) where
  slot : Fin k
  atom : Factor

/-- Koszul sign of moving the chosen mate through the intervening
letters. Even pairs cause no sign. -/
def pairSign {k : ℕ} (a : Tagged k) (between : List (Tagged k)) : ℂ :=
  if isOdd a.atom then (-1 : ℂ) ^ (between.filter (fun b => isOdd b.atom)).length else 1

def wickRec {k : ℕ} (x : Fin k → R4) : ℕ → List (Tagged k) → ℂ
  | 0, l => if l.isEmpty then 1 else 0
  | _+1, [] => 1
  | n+1, a :: l =>
      ∑ i : Fin l.length,
        if a.slot ≠ (l.get i).slot ∧ isOdd a.atom = isOdd (l.get i).atom then
          pairSign a (l.take i.val) *
          pairKernel a.atom (l.get i).atom (x a.slot - x (l.get i).slot) *
          wickRec x n (l.take i.val ++ l.drop (i.val+1))
        else 0

def wickWord {k : ℕ} (x : Fin k → R4) (w : Fin k → FreeMonoid Factor) : ℂ :=
  let l := (List.ofFn fun i => (FreeMonoid.toList (w i)).map fun p =>
    (⟨i,p⟩ : Tagged k)).flatten
  wickRec x l.length l

/-- Finite actual polynomial expansion; exact complex coefficients
from Raw. Same-slot contractions are omitted before any summation. -/
def rawMoment {k : ℕ} (x : Fin k → R4) (P : Fin k → Raw) : ℂ :=
  let c := fun i => FreeAlgebra.equivMonoidAlgebraFreeMonoid (P i)
  ∑ w ∈ Fintype.piFinset (fun i : Fin k => (c i).support),
    (∏ i, (c i) (w i)) * wickWord x w

/-- Native E4 time coordinate0 corresponds to old lattice index3.
This is exactly Trajectory.pos coordinate convention. -/
def oldCoords (x : E4) : R4 := fun μ => x (μ+1)

/-- The full nonlinear radial expansion is applied independently inside
each insertion, and normal Wick contraction only between insertions. -/
def pointRaw {k : ℕ} (x : Fin k → E4) (P : Fin k → Raw) : ℂ :=
  rawMoment (fun i => oldCoords (x i)) (fun i => RadialRaw.expand (P i))

#print axioms LinearJets.RadialGaussian.pairKernel
#print axioms LinearJets.RadialGaussian.wickRec
#print axioms LinearJets.RadialGaussian.rawMoment
#print axioms LinearJets.RadialGaussian.pointRaw
end RadialGaussian
end LinearJets
