import ChiralAlignment.Inputs
import FixedWords.Theory

/-! Adapted from AxialCurrent.Ordinary at the pinned commit. Use measured A fluxes and the dotted law at the actual fixed names on every selected programme. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace ChiralAlignment

open MagneticVacuum

open LatticeDag.BoundsSplit LatticeDag.Compact GoT.Theory LatticeDag.FieldNodes LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)
open FixedWords

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

open LatticeDag.Ordered in
theorem assemble (h : CalibratedOpen P op D X n o) (g : Grid D) (renorm : OneMap.Renorm X D) :
    Comparisons P D X o := by
  have hC := renorm.conventions
  have hz : ∀ i N V, D.z i N V 0 = 0 := fun i N V => (hC.linear i N V).map_zero
  have hs := fun i N V (c : ℂ) f => (hC.linear i N V).map_smul c f
  have many : FieldNodes.ManyFields D := many_N (D := o.notes D) hz h.contact.zero h.manyFields
  have mass : MassComparison P.R (tiedScalar P.R D) D :=
    mass_N (D := o.notes D) h.contact.massive h.contact.zero h.massComparison
  have refl : ReflectionPositive D := reflection_N (D := o.notes D)
    (fun μ V hV => by obtain ⟨S, h1, h2, h3⟩ := hC.orbit V hV; exact h2 _ (h3 μ V h1))
    h.contact.zero h.reflectionPositive
  have shift := gridTranslation_of_raw (LatticeMove.gridTranslation_raw D g) renorm.shift.translation
  have bound := bounded_many many
  have sc := tiedScalar_smul P.R D hs
  have nz := LatticeMap.vacuumNonzero P
  exact ⟨⟨g, hC, shift, refl, many, mass⟩,
    near_mean nz hC.span h.contact.massive (bounded_mass sc hs mass bound),
    massZero_of_near (atZero_eq renorm.atZero) (near_massZero nz (vac_zero P) hC.span sc hs mass bound)⟩

end ChiralAlignment

#print axioms ChiralAlignment.assemble
