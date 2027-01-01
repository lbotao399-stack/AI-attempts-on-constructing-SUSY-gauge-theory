import TargetFreeFlux.Base

/-! The same radial coordinate expansion before imposing any free
symbol relation. This provides finite raw words for explicit Wick
pairing. It is not a new classical field equation. -/
noncomputable section
open scoped BigOperators
open LatticeGap
namespace LinearJets
namespace RadialRaw

abbrev Dirs := List (Fin 4)
abbrev Jets := Dirs → Raw
abbrev ColourJets := Fin 3 → Jets

def leibniz : Dirs → Jets → Jets → Raw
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

def B (ρ σ : Fin 4) : ColourJets := fun a ds =>
  FreeAlgebra.ι ℂ (.curv ds ρ σ,a)

def X (α : Fin 4) : ColourJets := fun a ds =>
  FreeAlgebra.ι ℂ (.gluino ds α,a)

def potential (μ : Fin 4) : ColourJets := fun a ds =>
  ((1 : ℂ) / ((ds.length : ℂ) + 1)) •
    ∑ i : Fin ds.length, B (ds.get i) μ a
      (ds.take i.val ++ ds.drop (i.val + 1))

def F (ρ σ : Fin 4) : ColourJets :=
  B ρ σ + cross (potential ρ) (potential σ)

def D (μ : Fin 4) (V : ColourJets) : ColourJets :=
  d μ V + cross (potential μ) V

def covs (ds : Dirs) (V : ColourJets) : ColourJets := ds.foldr D V

def letter : Factor → Raw
  | (.curv ds ρ σ,a) => covs ds (F ρ σ) a []
  | (.gluino ds α,a) => covs ds (X α) a []

def expand : Raw →ₐ[ℂ] Raw := FreeAlgebra.lift ℂ letter

end RadialRaw
end LinearJets
