import RadialWickSymbol

/-! The same radial coordinate expansion before imposing any free
symbol relation. This provides finite raw words for explicit Wick
pairing. It is not a new classical field equation. -/
noncomputable section
open scoped BigOperators
open LatticeGap LatticeDag LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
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

def mapJets (V : ColourJets) : RadialWick.ColourJets :=
  fun a ds => symbol (V a ds)

theorem map_leibniz (ds : Dirs) (A B : Jets) :
    symbol (leibniz ds A B) =
      RadialWick.leibniz ds (fun t => symbol (A t)) (fun t => symbol (B t)) := by
  induction ds generalizing A B with
  | nil => exact map_mul _ _ _
  | cons μ ds ih => simp only [leibniz,RadialWick.leibniz,map_add,ih]

theorem map_cross (A B : ColourJets) :
    mapJets (cross A B) = RadialWick.cross (mapJets A) (mapJets B) := by
  funext a ds
  fin_cases a <;> simp [mapJets,cross,RadialWick.cross,jetsMul,RadialWick.jetsMul,
    map_leibniz,map_sub]

theorem map_potential (μ : Fin 4) :
    mapJets (potential μ) = RadialWick.potential μ := by
  funext a ds
  simp [mapJets,potential,RadialWick.potential,B,RadialWick.B,symbol,onFactor,map_sum,map_smul]

theorem map_F (ρ σ : Fin 4) : mapJets (F ρ σ) = RadialWick.F ρ σ := by
  funext a ds
  change symbol (B ρ σ a ds + cross (potential ρ) (potential σ) a ds) = _
  rw [map_add]
  have h := congrFun (congrFun (map_cross (potential ρ) (potential σ)) a) ds
  rw [show symbol (cross (potential ρ) (potential σ) a ds) = _ from h,
      map_potential,map_potential]
  rfl

theorem map_D (μ : Fin 4) (V : ColourJets) :
    mapJets (D μ V) = RadialWick.D μ (mapJets V) := by
  funext a ds
  change symbol (V a (ds ++ [μ]) + cross (potential μ) V a ds) = _
  rw [map_add]
  have h := congrFun (congrFun (map_cross (potential μ) V) a) ds
  rw [show symbol (cross (potential μ) V a ds) = _ from h,map_potential]
  rfl

theorem map_covs (ds : Dirs) (V : ColourJets) :
    mapJets (covs ds V) = RadialWick.covs ds (mapJets V) := by
  induction ds with
  | nil => rfl
  | cons μ ds ih =>
    change mapJets (D μ (covs ds V)) = RadialWick.D μ (RadialWick.covs ds (mapJets V))
    rw [map_D,ih]

theorem map_letter (p : Factor) : symbol (letter p) = RadialWick.letter p := by
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩
  · change mapJets (covs ds (F ρ σ)) a [] = RadialWick.covs ds (RadialWick.F ρ σ) a []
    rw [map_covs,map_F]
  · change mapJets (covs ds (X α)) a [] = RadialWick.covs ds (RadialWick.X α) a []
    rw [map_covs]
    rfl

theorem expand_symbol : symbol.comp expand = RadialWick.fullSymbol := by
  apply FreeAlgebra.hom_ext
  funext p
  simpa only [AlgHom.comp_apply,expand,RadialWick.fullSymbol,FreeAlgebra.lift_ι_apply]
    using map_letter p

#print axioms LinearJets.RadialRaw.map_leibniz
#print axioms LinearJets.RadialRaw.map_cross
#print axioms LinearJets.RadialRaw.map_potential
#print axioms LinearJets.RadialRaw.map_F
#print axioms LinearJets.RadialRaw.map_D
#print axioms LinearJets.RadialRaw.map_covs
#print axioms LinearJets.RadialRaw.map_letter
#print axioms LinearJets.RadialRaw.expand_symbol
end RadialRaw
end LinearJets
