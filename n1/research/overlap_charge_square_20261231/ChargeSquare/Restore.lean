import ChargeSquare.FromWard

/-! Discharge the missing leaf for every admissible limit theory, with the given choices unchanged. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

open LatticeGap.Xi LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

/-- The original rSquareHalf leaf, at every limit. Prove the rotation comparison
in ShortDistanceFrame independently of this square. A proof needing the square
later in the frame may use from_ordered as soon as that comparison is available.
The other inputs, in particular HalfMultiplet, must also be supplied independently. -/
theorem supply_square (h : OpenRest P op D X n o) (choice : Energy.Choice P.tr)
    (g : Grid D) (renorm : OneMap.Renorm X D) (list : ListConditions n)
    (q : Recon.Quarter.QuarterConditions P.R n) (G : Selection P.R → Points)
    (t : Selection P.R → Mixture) (a : Theories P op n o G t) :
    RSquareHalf (withLimit P t) := by
  have l := h.lattice g renorm list
  have pt := h.points choice g l q
  have f := facts_of_words choice g l pt a.words a.smooth
  have b := bounds_of_ordered l.renorm ⟨g, l.translation⟩ l.contact l.filled l.reflection l.mass
  have box := Energy.boxFlux_of_formula b (Energy.fluxFormula_of_half l.list.mirror.toMirrorNames l.flux)
  have lr := h.latticeRotations G a.toWords choice box q.maps
  exact from_ordered (P := withLimit P t) (G := G) choice g (l.withLimit t) a.words
    ((pt G a.words a.smooth).withLimit t) ⟨f.points,f.trans,f.rot,f.der,f.refl,f.bound⟩
    a.chosen a.named a.supplied ⟨lr.quarter,lr.reflected⟩ q.current
    (h.stressWard G t a) (h.halfMultiplet G t a) (rotation_part (h.shortDistanceFrame G t a))

theorem OpenRest.restore (h : OpenRest P op D X n o) (choice : Energy.Choice P.tr)
    (g : Grid D) (renorm : OneMap.Renorm X D) (list : ListConditions n)
    (q : Recon.Quarter.QuarterConditions P.R n) : OpenLeaves P op D X n o :=
  { h with rSquareHalf := supply_square h choice g renorm list q }

theorem ZeroRest.restore (h : ZeroRest P op D X n o) (choice : Energy.Choice P.tr)
    (g : Grid D) (renorm : OneMap.Renorm X D) (list : ListConditions n)
    (q : Recon.Quarter.QuarterConditions P.R n) (m : Massless P D o) : MasslessLeaves P op D X n o := by
  have r : OpenRest P op D X n o :=
    ⟨h.toRemaining, m.massComparison, m.contact h.contactZero⟩
  exact { h with rSquareHalf := supply_square r choice g renorm list q }

end ChargeSquare

#print axioms ChargeSquare.supply_square
#print axioms ChargeSquare.OpenRest.restore
#print axioms ChargeSquare.ZeroRest.restore
