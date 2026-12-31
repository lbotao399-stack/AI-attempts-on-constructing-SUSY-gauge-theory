import FixedWords.Inputs

/-! Use the same ordinary and ordered fields on a trajectory of mass zero (LatticeOpen.Massless). -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open GoT.Theory LatticeGap.Xi LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

open LatticeDag.Ordered

theorem contact_N (h : Massless P D o) (c : Ordered.ContactIsLowerN (tr := massless P.tr) D.G D.R D.z (atZero o.R0) o.z0) : ContactN D o := by
  refine ⟨?_, c⟩
  have e : atZero P.R = D.R := Ordered.atZero_eq h.plain
  obtain ⟨r, c⟩ := c
  rw [tiedScalar_massless h.mass e (LatticeMap.vacuumNonzero P), h.ordered, h.scalar]
  refine ⟨r, c.mono fun i c 𝓥 k δ M η a b d => (c 𝓥 k δ M η a b d).mono fun N c w hw => ?_⟩
  have := c w ⟨hw.len, hw.label, hw.inside, hw.norm, hw.sep⟩
  rwa [← e, wordVal_atZero h.mass, wordO_atZero h.mass] at this

theorem ZeroRest.on_zero (h : ZeroRest P op D X n o) (m : Massless P D o) : OpenRest P op D X n o :=
  { h.toRemaining with massComparison := m.massComparison, contact := contact_N m h.contactZero }

end FixedWords

#print axioms FixedWords.contact_N
#print axioms FixedWords.ZeroRest.on_zero
