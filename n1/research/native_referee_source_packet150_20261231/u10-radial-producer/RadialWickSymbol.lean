import JetProbe
import PrbCentral

/-! Literal full radial-gauge symbol, in contrast to the leading
LinearJets.symbol. All derivatives and all nonlinear colors are retained.
Definitions are source-level for pinned Lean 4.19. -/
noncomputable section
open scoped BigOperators
open LatticeGap LatticeDag LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
namespace LinearJets
namespace RadialWick

abbrev Dirs := List (Fin 4)
abbrev Jets := Dirs → Alg
abbrev ColourJets := Fin 3 → Jets

/-- Each occurrence of a derivative is independently distributed over
the two factors. In particular repeated indices retain multiplicity.
Read derivative lists from the inner (last) end, as in flat/covs. -/
def leibniz : Dirs → Jets → Jets → Alg
  | [], A, B => A [] * B []
  | μ :: ds, A, B =>
      leibniz ds (fun t => A (t ++ [μ])) B +
      leibniz ds A (fun t => B (t ++ [μ]))

def jetsMul (A B : Jets) : Jets :=
  fun ds => leibniz ds.reverse A B

def d (μ : Fin 4) (A : ColourJets) : ColourJets :=
  fun a ds => A a (ds ++ [μ])

def cross (A B : ColourJets) : ColourJets :=
  ![jetsMul (A 1) (B 2) - jetsMul (A 2) (B 1),
    jetsMul (A 2) (B 0) - jetsMul (A 0) (B 2),
    jetsMul (A 0) (B 1) - jetsMul (A 1) (B 0)]

/-- Literal ordinary free curvature and spinor jets (the exact existing
Weyl-symbol dictionary). -/
def B (ρ σ : Fin 4) : ColourJets := fun a ds =>
  ev (embedColour a (multiply (moment ds) (curvatureSymbol ρ σ)))

def X (α : Fin 4) : ColourJets := fun a ds =>
  od (embedColour a (multiply (moment ds) (spinor α)))

/-- Radial gauge, A_μ(x)=∫₀¹ t x^ρ B_ρμ(tx) dt.
For m derivatives at zero, each possible removal of a position contributes
one ordinary curvature jet, with common coefficient 1/(m+1).
Indices repeated in ds are distinct positions, and A(0)=0. -/
def potential (μ : Fin 4) : ColourJets := fun a ds =>
  ((1 : ℂ) / ((ds.length : ℂ) + 1)) •
    ∑ i : Fin ds.length, B (ds.get i) μ a
      (ds.take i.val ++ ds.drop (i.val + 1))

/-- Full interacting curvature evaluated in free radial coordinates.
The exact radial identity dA=B uses the ordinary closed curvature jets. -/
def F (ρ σ : Fin 4) : ColourJets :=
  B ρ σ + cross (potential ρ) (potential σ)

/-- Full covariant derivative in the same radial coordinate polynomial. -/
def D (μ : Fin 4) (V : ColourJets) : ColourJets :=
  d μ V + cross (potential μ) V

def covs (ds : Dirs) (V : ColourJets) : ColourJets :=
  ds.foldr D V

def letter : Factor → Alg
  | (.curv ds ρ σ,a) => covs ds (F ρ σ) a []
  | (.gluino ds α,a) => covs ds (X α) a []

/-- This actual nonlinear raw polynomial is the input to Wick pairing;
do not replace it by LinearJets.symbol at high weight. -/
def fullSymbol : Raw →ₐ[ℂ] Alg := FreeAlgebra.lift ℂ letter

theorem pot0 (μ : Fin 4) (a : Fin 3) : potential μ a [] = 0 := by
  simp [potential]

theorem mul0 (A B : Jets) : jetsMul A B [] = A [] * B [] := rfl

theorem cross0_left (A B : ColourJets) (h : ∀ a, A a [] = 0)
    (a : Fin 3) : cross A B a [] = 0 := by
  fin_cases a <;> simp [cross,jetsMul,leibniz,h]

theorem curvature0 (ρ σ : Fin 4) (a : Fin 3) : F ρ σ a [] = B ρ σ a [] := by
  change B ρ σ a [] + cross (potential ρ) (potential σ) a [] = _
  rw [cross0_left _ _ (pot0 ρ),add_zero]

theorem derivative0 (μ : Fin 4) (V : ColourJets) (a : Fin 3) :
    D μ V a [] = V a [μ] := by
  change V a ([] ++ [μ]) + cross (potential μ) V a [] = _
  rw [cross0_left _ _ (pot0 μ),add_zero]
  rfl

theorem low_curvature (ρ σ : Fin 4) (a : Fin 3) :
    fullSymbol (FreeAlgebra.ι ℂ (.curv [] ρ σ,a)) =
      symbol (FreeAlgebra.ι ℂ (.curv [] ρ σ,a)) := by
  simp only [fullSymbol,symbol,FreeAlgebra.lift_ι_apply]
  exact curvature0 ρ σ a

theorem low_spinor (α : Fin 4) (a : Fin 3) :
    fullSymbol (FreeAlgebra.ι ℂ (.gluino [] α,a)) =
      symbol (FreeAlgebra.ι ℂ (.gluino [] α,a)) := by
  simp only [fullSymbol,symbol,FreeAlgebra.lift_ι_apply]
  rfl

theorem low_spinor_derivative (μ α : Fin 4) (a : Fin 3) :
    fullSymbol (FreeAlgebra.ι ℂ (.gluino [μ] α,a)) =
      symbol (FreeAlgebra.ι ℂ (.gluino [μ] α,a)) := by
  simp only [fullSymbol,symbol,FreeAlgebra.lift_ι_apply]
  exact derivative0 μ (X α) a

#print axioms LinearJets.RadialWick.pot0
#print axioms LinearJets.RadialWick.mul0
#print axioms LinearJets.RadialWick.cross0_left
#print axioms LinearJets.RadialWick.curvature0
#print axioms LinearJets.RadialWick.derivative0
#print axioms LinearJets.RadialWick.low_curvature
#print axioms LinearJets.RadialWick.low_spinor
#print axioms LinearJets.RadialWick.low_spinor_derivative
end RadialWick
end LinearJets
