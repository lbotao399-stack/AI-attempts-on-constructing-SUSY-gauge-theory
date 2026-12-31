import ActualComparisonCanonicalCAR432
import ActualOccupiedRegularBandSymbolAndPath432

/-!
Corrected actual relative-tree gauge: exact finite onsite normal-order
minor roster inserted at the right of the prior whole repair regions.
Mathematical Gamma_2(I+D) identity is in the independently reviewed
companion source. This file gives the literal physical CAR coefficient
and signed-slot list, not a replay of its Fock-state intertwining.
-/
noncomputable section
namespace Step17Source.Occupied.Marked.RelativeTree
open Step17Source.Occupied.Marked
open XuGap.ActualWickOrderedRecords851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators

abbrev OnsiteIndex := Fin 12

def onsiteSpin (i : OnsiteIndex) : Fin 4 :=
  ⟨i.val / 3, by omega⟩

def onsiteColor (i : OnsiteIndex) : Fin 3 :=
  ⟨i.val % 3, by omega⟩

variable {N : ℕ+}

/-- The literal physical coordinate in canonical spin-major/color-minor
order at the SAME true fine site. -/
def onsiteSlot (x : Paper.Lattice N) (i : OnsiteIndex) :
    Paper.Component N :=
  (x, (onsiteSpin i, onsiteColor i))

def onsiteIndexOf (s : Fin 4) (c : Fin 3) : OnsiteIndex :=
  ⟨3 * s.val + c.val, by omega⟩

theorem onsiteSpin_indexOf (s : Fin 4) (c : Fin 3) :
    onsiteSpin (onsiteIndexOf s c) = s := by
  apply Fin.ext
  change (3 * s.val + c.val) / 3 = s.val
  omega

theorem onsiteColor_indexOf (s : Fin 4) (c : Fin 3) :
    onsiteColor (onsiteIndexOf s c) = c := by
  apply Fin.ext
  change (3 * s.val + c.val) % 3 = c.val
  omega

theorem onsiteSlot_injective (x : Paper.Lattice N) :
    Function.Injective (onsiteSlot x) := by
  intro i j h
  have hs := congrArg (fun z : Paper.Component N => z.2.1.val) h
  have hc := congrArg (fun z : Paper.Component N => z.2.2.val) h
  change i.val / 3 = j.val / 3 at hs
  change i.val % 3 = j.val % 3 at hc
  apply Fin.ext
  omega

/-- The actual root-fixed relative frame: no gauge logarithm. The two
functions supplied by the actual same-tree record have their own true
raw/repaired tree products. -/
def actualRelativeTreeFrame
    (Traw Tstar : Paper.Lattice N → Paper.SU2) (x : Paper.Lattice N) :
    Paper.SU2 :=
  (Traw x)⁻¹ * Tstar x

/-- Exact one-particle (R_x^-1−1) entry in the physical adjoint-color
spin-blind basis. -/
def actualRelativeOnsiteD (r : Paper.SU2) (i j : OnsiteIndex) : ℂ :=
  (if onsiteSpin i = onsiteSpin j then
      (Paper.adjoint r⁻¹ (onsiteColor i) (onsiteColor j) : ℂ)
    else 0) - (if i = j then 1 else 0)

/-- Filter the literal increasing Fin12 roster, retaining its order.
No arbitrary ordering by Fintype equivalence is used for the determinant.
-/
def onsiteOrderedSubset (I : Finset OnsiteIndex) : List OnsiteIndex :=
  (List.finRange 12).filter (fun i => decide (i ∈ I))

/-- Each actual normal-order coefficient has two same-size canonical
subsets, including the empty word. -/
abbrev OnsiteMinor :=
  { p : Finset OnsiteIndex × Finset OnsiteIndex //
    (onsiteOrderedSubset p.1).length = (onsiteOrderedSubset p.2).length }

def actualRelativeOnsiteMinorMatrix (r : Paper.SU2) (p : OnsiteMinor) :
    Matrix (Fin (onsiteOrderedSubset p.val.1).length)
      (Fin (onsiteOrderedSubset p.val.1).length) ℂ :=
  fun i j =>
    actualRelativeOnsiteD r ((onsiteOrderedSubset p.val.1).get i)
      ((onsiteOrderedSubset p.val.2).get (Fin.cast p.property j))

def actualRelativeOnsiteMinorCoeff (r : Paper.SU2) (p : OnsiteMinor) : ℂ :=
  Matrix.det (actualRelativeOnsiteMinorMatrix r p)

/-- Creations in increasing order, removals in REVERSE increasing
order. This is the actual ordinary CAR word, not its separate symbol.
-/
def actualRelativeOnsiteMinorWord
    (x : Paper.Lattice N) (p : OnsiteMinor) :
    List (SignedSlot (Paper.Component N)) :=
  ((onsiteOrderedSubset p.val.1).map (fun i => Sum.inl (onsiteSlot x i))) ++
    ((onsiteOrderedSubset p.val.2).reverse.map
      (fun j => Sum.inr (onsiteSlot x j)))

theorem actualRelativeOnsiteMinorWord_length
    (x : Paper.Lattice N) (p : OnsiteMinor) :
    (actualRelativeOnsiteMinorWord x p).length =
      2 * (onsiteOrderedSubset p.val.1).length := by
  simp only [actualRelativeOnsiteMinorWord, List.length_append,
    List.length_map, List.length_reverse]
  rw [←p.property]
  omega

/-- Finite actual comparison-letter list: one minor per ordered pair
of subsets, zero minors retained harmlessly, no per-state inverse.
-/
def actualRelativeOnsiteTerms
    (Traw Tstar : Paper.Lattice N → Paper.SU2) (x : Paper.Lattice N) :
    List (PhysicalComparisonTerm (Paper.Component N)) :=
  (Finset.univ : Finset OnsiteMinor).toList.map fun p =>
    (actualRelativeOnsiteMinorCoeff (actualRelativeTreeFrame Traw Tstar x) p,
      actualRelativeOnsiteMinorWord x p)

/-- Insert at RIGHT of the prior ordered single-lattice restoration list.
The original entire CAR product is exteriorized ONCE; not one symbol
per onsite rotation. The site list is the actual designated support
registry, not an independently chosen mask. -/
def actualRelativeRestoredComparisonCAR
    (prior : List (List (PhysicalComparisonTerm (Paper.Component N))))
    (Traw Tstar : Paper.Lattice N → Paper.SU2)
    (sites : List (Paper.Lattice N)) (_hSites : sites.Nodup) :
    ActualComparisonClifford (Paper.Component N) :=
  actualWholeComparisonCAR
    (prior ++ sites.map (actualRelativeOnsiteTerms Traw Tstar))

def actualRelativeRestoredComparisonSymbol
    (prior : List (List (PhysicalComparisonTerm (Paper.Component N))))
    (Traw Tstar : Paper.Lattice N → Paper.SU2)
    (sites : List (Paper.Lattice N)) (hSites : sites.Nodup) :
    ActualComparisonExterior (Paper.Component N) :=
  actualComparisonSymbolMap (actualRelativeRestoredComparisonCAR
    prior Traw Tstar sites hSites)

end Step17Source.Occupied.Marked.RelativeTree
#print axioms Step17Source.Occupied.Marked.RelativeTree.actualRelativeOnsiteMinorWord_length

#print axioms Step17Source.Occupied.Marked.RelativeTree.onsiteSlot_injective
