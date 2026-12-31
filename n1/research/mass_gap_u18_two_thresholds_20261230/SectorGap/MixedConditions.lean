import SectorGap.MixedFunctions
import SectorGap.MixedSquare

/-!
# Remove one hypothesis without changing any limit supplier

The two structures below are checked against the original contract.
The square is recovered for every choice of separated functions
and every limit satisfying the previous clauses.
-/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag
open LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split
open LatticeDag.NameList LatticeDag.Construct
open LatticeDag.RingSplit.FreeModel (freeM)
namespace SectorGap.MixedSupply

structure TheoryBefore (P : Programme) (E : Euclid P) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  -- charges
  stress : WardLabels.StressWard P
  spin : CurrentSpinHalf P
  half : Action.HalfMultiplet P
  -- the ring relation
  charge : RingSplit.LatticeCharge X E n
  frame : RingSplit.ShortDistanceFrame freeM P
  expand : RingSplit.ExpansionBound P
  ranks : UV.MixedRanks P

structure Before (P : Programme) (op : Selection P.R → Moves) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  points : ∀ G : Selection P.R → Points, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ → SmoothPoints (P := P) ⟨opsOf op, G⟩ → PointInputs P ⟨opsOf op, G⟩ n
  limit : ∀ G : Selection P.R → Points, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ → SmoothPoints (P := P) ⟨opsOf op, G⟩ → ∀ t : Selection P.R → Mixture,
    Chosen (withLimit P t) ⟨opsOf op, G⟩ → Named (withLimit P t) n → Action.Supplied (withLimit P t) → TheoryBefore (withLimit P t) ⟨opsOf op, G⟩ (auxOf X t) n (fieldsOf o t)

variable {P : Programme} {op : Selection P.R → Moves} {D : Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem restore (choice : Energy.Choice P.tr) (g : Grid D)
    (l : WindowLattice P op D X n o) (h : Before P op X n o) : Remaining P op X n o := by
  refine ⟨h.points,?_⟩
  intro G sw sm t chosen named sup
  have f := all_functions choice g l h.points sw sm
  have p := Suppliers.points (h.points G sw sm)
  have a := h.limit G sw sm t chosen named sup
  have z := axial (P := withLimit P t) (G := G) choice g (l.withLimit t) sw (p.withLimit t)
    ⟨f.points,f.trans,f.rot,f.der,f.refl,f.bound⟩ chosen named sup
    a.stress a.spin a.half a.frame
  exact ⟨a.stress,a.spin,z,a.half,a.charge,a.frame,a.expand,a.ranks⟩

theorem forget (h : Remaining P op X n o) : Before P op X n o := by
  refine ⟨h.points,?_⟩
  intro G sw sm t c d e
  have a := h.limit G sw sm t c d e
  exact ⟨a.stress,a.spin,a.half,a.charge,a.frame,a.expand,a.ranks⟩

theorem same (choice : Energy.Choice P.tr) (g : Grid D) (l : WindowLattice P op D X n o) :
    Before P op X n o ↔ Remaining P op X n o :=
  ⟨restore choice g l,forget⟩

end SectorGap.MixedSupply

#print axioms SectorGap.MixedSupply.restore
#print axioms SectorGap.MixedSupply.forget
#print axioms SectorGap.MixedSupply.same
