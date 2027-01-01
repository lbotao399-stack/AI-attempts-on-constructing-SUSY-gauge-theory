import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.LinearAlgebra.Quotient.Basic
import XuGap.ActualU1FiniteInput

/-!
# Gauge invariant local polynomials, on the lattice and in the classical theory

A polynomial is written once, as an element of a free algebra. It is then read in two ways: on a
link configuration, where it is the lattice field, and on smooth fields, where it is the classical
polynomial. A `Label` is a classical polynomial. No field equation is used.
[OA Fields all dimensions §1, Lemma 1 and (4)]

Lattice axes are those of the module U01: `0,1,2` are space and `3` is the notes' axis 4.
Weights are counted in halves: curvature 4, gluino 3, derivative 2.
-/

noncomputable section

open scoped BigOperators ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01

namespace LatticeGap

/-! ## Polynomials as words -/

/-- One factor: covariant derivatives in the listed directions of a curvature component or of a
gluino component. The first direction of the list acts last. -/
inductive Letter
  | curv (ds : List (Fin 4)) (ρ σ : Fin 4)
  | gluino (ds : List (Fin 4)) (α : Fin 4)
  deriving DecidableEq

/-- Twice the dimension. -/
def Letter.weight : Letter → ℕ
  | curv ds _ _ => 4 + 2 * ds.length
  | gluino ds _ => 3 + 2 * ds.length

/-- One more derivative. -/
def Letter.der (μ : Fin 4) : Letter → Letter
  | curv ds ρ σ => curv (μ :: ds) ρ σ
  | gluino ds α => gluino (μ :: ds) α

/-- A factor with a color index. -/
abbrev Factor := Letter × Fin 3

/-- Polynomials in the factors. The order of the factors is kept. -/
abbrev Raw := FreeAlgebra ℂ Factor

def wordWeight (l : List Factor) : ℕ := (l.map fun p => p.1.weight).sum

def word (l : List Factor) : Raw := (l.map (FreeAlgebra.ι ℂ)).prod

/-- The coefficient of a word. -/
def coeff (l : List Factor) (P : Raw) : ℂ :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid P).coeff (FreeMonoid.ofList l)

/-- Polynomials of dimension at most `n/2` without a constant term. -/
def rawDim (n : ℕ) : Submodule ℂ Raw :=
  Submodule.span ℂ {P | ∃ l : List Factor, l ≠ [] ∧ wordWeight l ≤ n ∧ P = word l}

/-- A constant rotation of the color. -/
def turn (u : SU2) : Raw →ₐ[ℂ] Raw :=
  FreeAlgebra.lift ℂ fun p => ∑ b, (adjColor u p.2 b : ℂ) • FreeAlgebra.ι ℂ (p.1, b)

/-- Gauge invariant polynomials of dimension at most `n/2`. -/
def polyDim (n : ℕ) : Submodule ℂ Raw where
  carrier := {P | P ∈ rawDim n ∧ ∀ u, turn u P = P}
  zero_mem' := ⟨zero_mem _, fun u => map_zero _⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun u => by rw [map_add, a.2, b.2]⟩
  smul_mem' c _ a := ⟨Submodule.smul_mem _ c a.1, fun u => by rw [map_smul, a.2]⟩

/-! ## Classical values -/

abbrev R4 := Fin 4 → ℝ

/-- The partial derivative in a lattice direction. -/
def partialD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Fin 4) (f : R4 → E) :
    R4 → E := fun x => fderiv ℝ f x (Pi.single μ 1)

/-- The cross product of color vectors. The generators obey `[T_a, T_b] = ε_{abc} T_c`. -/
def cross (v w : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]

/-- A smooth gauge potential, and the coefficients of a gluino field `Σ_k ψ_k θ_k` with
anticommuting `θ_k`. -/
structure Smooth where
  A : Fin 4 → R4 → Fin 3 → ℝ
  A_smooth : ∀ μ, ContDiff ℝ ∞ (A μ)
  size : ℕ
  ψ : Fin size → Fin 4 → R4 → Fin 3 → ℂ
  ψ_smooth : ∀ k α, ContDiff ℝ ∞ (ψ k α)

namespace Smooth

variable (Φ : Smooth)

def pot (μ : Fin 4) (x : R4) : Fin 3 → ℂ := fun a => (Φ.A μ x a : ℂ)

/-- `D_μ v = ∂_μ v + A_μ × v`. -/
def cov (μ : Fin 4) (v : R4 → Fin 3 → ℂ) : R4 → Fin 3 → ℂ :=
  fun x => partialD μ v x + cross (Φ.pot μ x) (v x)

def covs (ds : List (Fin 4)) (v : R4 → Fin 3 → ℂ) : R4 → Fin 3 → ℂ := ds.foldr Φ.cov v

/-- `F_{ρσ} = ∂_ρ A_σ - ∂_σ A_ρ + A_ρ × A_σ`. -/
def curvature (ρ σ : Fin 4) : R4 → Fin 3 → ℂ :=
  fun x => partialD ρ (Φ.pot σ) x - partialD σ (Φ.pot ρ) x + cross (Φ.pot ρ x) (Φ.pot σ x)

abbrev Grassmann (n : ℕ) := ExteriorAlgebra ℂ (Fin n → ℂ)

/-- The value of a factor at the origin. -/
def factor : Factor → Grassmann Φ.size
  | (.curv ds ρ σ, a) => algebraMap ℂ _ (Φ.covs ds (Φ.curvature ρ σ) 0 a)
  | (.gluino ds α, a) => ExteriorAlgebra.ι ℂ fun k => Φ.covs ds (Φ.ψ k α) 0 a

/-- The value of a polynomial at the origin. -/
def value : Raw →ₐ[ℂ] Grassmann Φ.size := FreeAlgebra.lift ℂ Φ.factor

/-- Solutions of the free equations in radial gauge: `x·A = 0`, `∂_μ (∂_μ A_ν - ∂_ν A_μ) = 0`,
`γ·∂ψ = 0`. In this gauge a polynomial in the curvature and its covariant derivatives becomes a
polynomial in `dA`. [OA Fields all dimensions (1), Lemma 1] -/
structure Free : Prop where
  radial : ∀ x a, ∑ μ, x μ * Φ.A μ x a = 0
  maxwell : ∀ ν x, ∑ μ, partialD μ (fun y => partialD μ (Φ.A ν) y - partialD ν (Φ.A μ) y) x = 0
  dirac : ∀ k α x, ∑ μ, ∑ β, gammaSpin μ α β • partialD μ (Φ.ψ k β) x = 0

end Smooth

/-- Polynomials that vanish on all smooth fields. -/
def classicalZero : Submodule ℂ Raw := ⨅ Φ : Smooth, LinearMap.ker Φ.value.toLinearMap

/-- Classical polynomials. -/
abbrev Classical := Raw ⧸ classicalZero

/-- Labels of dimension at most `n/2`. For `n = 6,7,8` the new ones number 6, 24, 85. -/
def labelsUpTo (n : ℕ) : Submodule ℂ Classical := (polyDim n).map classicalZero.mkQ

/-- The labels of local fields: gauge invariant classical polynomials without constant term. Total
derivatives are included and no field equation is used. -/
def labels : Submodule ℂ Classical := ⨆ n, labelsUpTo n

abbrev Label := labels

def Label.dim (n : ℕ) : Submodule ℂ Label := (labelsUpTo n).comap labels.subtype

/-- The value of a classical polynomial at the origin. -/
def Smooth.eval (Φ : Smooth) : Classical →ₗ[ℂ] Smooth.Grassmann Φ.size :=
  classicalZero.liftQ Φ.value.toLinearMap (iInf_le (fun Φ : Smooth => LinearMap.ker Φ.value.toLinearMap) Φ)

/-- The labels whose Wick polynomial is zero in the theory of three free photons and three free
gluinos. [OA Schedule field equations §1, Lemma 1] `IsLatticeLimit.null` uses only the dimensions of
`freeNull ⊓ Label.dim n`, not which labels are in it.

The fields solve the **linear** equations, but `eval` keeps the commutators in `cov` and `curvature`.
This is intended. In radial gauge `A` is a linear function of `dA`, so a label is one polynomial in free
fields: its image under [OA Fields all dimensions (1), Lemma 1]. A commutator is the part of this
polynomial with more fields. For example `[D₀,D₁]F₀₂ = F₀₁ × F₀₂`, and its square is a nonzero product of four free
photons, so this label is not null. The number of labels in `freeNull` of each dimension is
the one of the leading symbols: restriction from all jets to jets of solutions is onto and
keeps the dimension. `check_free_rank.py` compares the ranks with Table 1 of the note. -/
def freeNull : Submodule ℂ Label :=
  ⨅ Φ : {Φ : Smooth // Φ.Free}, LinearMap.ker (Φ.1.eval ∘ₗ labels.subtype)

/-! ## Lattice values

The anticommuting variables of a finite lattice are kept as free symbols. The Berezin integral of
U01 is a linear functional on words in these symbols. -/

variable {n : ℕ} [NeZero n]

/-- Words in the slots of the Majorana field, with coefficients. -/
abbrev Obs (n : ℕ) := FreeAlgebra ℂ (Slot n)

/-- The linear field `Σ_i f_i ψ_i`. -/
def row (f : Slot n → ℂ) : Obs n := ∑ i, f i • FreeAlgebra.ι ℂ i

/-- The Berezin integral with the weight `exp ½ψCDψ` of U01, on each word. -/
def berezin (U : Config n) (m : ℝ) : Obs n →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun l : FreeMonoid (Slot n) =>
      fieldWord U m l.toList.length fun j i => if i = l.toList.get j then 1 else 0) ∘ₗ
    ({ toFun := MonoidAlgebra.coeff, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      MonoidAlgebra ℂ (FreeMonoid (Slot n)) →ₗ[ℂ] (FreeMonoid (Slot n) →₀ ℂ)) ∘ₗ
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)).toLinearMap

/-- The expectation of the regulator: gauge weight and Pfaffian over the one undivided vacuum. All
index sectors are summed. -/
def expect (β m : ℝ) (O : Config n → Obs n) : ℂ :=
  (∫ U, (gaugeDensity β U : ℂ) * berezin U m (O U) ∂linkMeasure n) / denominator (n := n) β m

/-- The centered covariant difference on a color triplet, in lattice units. -/
def colorDiff (U : Config n) (μ : Fin 4) (v : Site n → Fin 3 → ℂ) : Site n → Fin 3 → ℂ :=
  fun x a => (1 / 2 : ℂ) * ((∑ b, (adjColor (U (x, μ)) a b : ℂ) * v (advance x μ) b) -
    ∑ b, (adjColor (U (retreat x μ, μ)) b a : ℂ) * v (retreat x μ) b)

/-- The centered covariant difference on the gluino, as a matrix. It is the difference in the
Wilson operator of U01, with the antiperiodic seam. -/
def spinDiffs (U : Config n) (ds : List (Fin 4)) : Op n :=
  ds.foldr (fun μ M => wilsonDiff U μ * M) 1

/-- The value of a factor at a site, in lattice units. -/
def factorAt (U : Config n) (x : Site n) : Factor → Obs n
  | (.curv ds ρ σ, a) => algebraMap ℂ _
      (ds.foldr (colorDiff U) (fun y b => (curvatureCoord U y ρ σ b : ℂ)) x a)
  | (.gluino ds α, a) => row (spinDiffs U ds (x, α, a))

/-- The value in physical units: a factor of dimension `w` carries `a^{-w}`. -/
def polyAt (a : ℝ) (U : Config n) (x : Site n) : Raw →ₐ[ℂ] Obs n :=
  FreeAlgebra.lift ℂ fun p => ((a ^ (-(p.1.weight : ℝ) / 2) : ℝ) : ℂ) • factorAt U x p

end LatticeGap
