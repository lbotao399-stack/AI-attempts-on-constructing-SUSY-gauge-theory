import SectorGap.MixedConditions
import SectorGap.DipoleJoint

/-!
# Replacing two independent continuum inputs by a regulator panel

A single panel works for every choice of the separated point
functions and every admissible reconstruction. For the converse we
construct one such choice, so the universal clauses cannot pass
merely because they have no instances.
-/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag
open LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split
open LatticeDag.NameList LatticeDag.Construct
open LatticeDag.RingSplit.FreeModel (freeM)
namespace SectorGap.DipoleSupply

structure TheoryBefore (P : Programme) (E : Euclid P) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  -- charges
  stress : WardLabels.StressWard P
  -- the ring relation
  charge : RingSplit.LatticeCharge X E n
  frame : RingSplit.ShortDistanceFrame freeM P
  expand : RingSplit.ExpansionBound P
  ranks : UV.MixedRanks P

structure Before (P : Programme) (op : Selection P.R → Moves) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  panel : ∀ s, Dipole.joint s (opsOf op s) n
  points : ∀ G : Selection P.R → Points, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ → SmoothPoints (P := P) ⟨opsOf op, G⟩ → PointInputs P ⟨opsOf op, G⟩ n
  limit : ∀ G : Selection P.R → Points, Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩ → SmoothPoints (P := P) ⟨opsOf op, G⟩ → ∀ t : Selection P.R → Mixture,
    Chosen (withLimit P t) ⟨opsOf op, G⟩ → Named (withLimit P t) n → Action.Supplied (withLimit P t) → TheoryBefore (withLimit P t) ⟨opsOf op, G⟩ (auxOf X t) n (fieldsOf o t)

variable {P : Programme} {op : Selection P.R → Moves} {D : Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem restore (choice : Energy.Choice P.tr) (g : Grid D)
    (l : WindowLattice P op D X n o) (h : Before P op X n o) :
    MixedSupply.Before P op X n o := by
  refine ⟨h.points,?_⟩
  intro G sw sm t chosen named sup
  have f := MixedSupply.all_functions choice g l h.points sw sm
  have ft : LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ :=
    ⟨f.points,f.trans,f.rot,f.der,f.refl,f.bound⟩
  have a := h.limit G sw sm t chosen named sup
  obtain ⟨spin,half⟩ := (Dipole.joint_laws ft Suppliers.fields chosen named l.list.dims
    (ChargeSquare.rotation_part a.frame)).mpr (fun s _ => h.panel s)
  exact ⟨a.stress,spin,half,a.charge,a.frame,a.expand,a.ranks⟩

theorem extract (choice : Energy.Choice P.tr) (g : Grid D)
    (l : WindowLattice P op D X n o) (h : MixedSupply.Before P op X n o) :
    Before P op X n o := by
  refine ⟨?_,h.points,?_⟩
  · obtain ⟨G,sw,sm,build⟩ := UV.functions choice g l
    have p := Suppliers.points (h.points G sw sm)
    have f := build p
    obtain ⟨t,chosen,named,sup⟩ := UV.limits choice Suppliers.fields g l sw p f
    have ft : LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ :=
      ⟨f.points,f.trans,f.rot,f.der,f.refl,f.bound⟩
    have a := h.limit G sw sm t chosen named sup
    obtain ⟨_,_,_,_,en⟩ := MixedSupply.balance (P := withLimit P t) (G := G)
      choice g (l.withLimit t) sw (p.withLimit t) ft chosen named
    have pay := (Dipole.joint_laws ft Suppliers.fields chosen named l.list.dims
      (ChargeSquare.rotation_part a.frame)).mp ⟨a.spin,a.half⟩
    exact fun s => pay s (en s)
  intro G sw sm t chosen named sup
  have a := h.limit G sw sm t chosen named sup
  exact ⟨a.stress,a.charge,a.frame,a.expand,a.ranks⟩

theorem same (choice : Energy.Choice P.tr) (g : Grid D)
    (l : WindowLattice P op D X n o) :
    Before P op X n o ↔ MixedSupply.Before P op X n o :=
  ⟨restore choice g l,extract choice g l⟩

end SectorGap.DipoleSupply

#print axioms SectorGap.DipoleSupply.restore
#print axioms SectorGap.DipoleSupply.extract
#print axioms SectorGap.DipoleSupply.same
