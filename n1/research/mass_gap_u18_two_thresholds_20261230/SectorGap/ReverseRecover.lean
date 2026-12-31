import SectorGap.ReverseGlobal
import SectorGap.ReverseTally

/-!
# Recover all three laws before the charge algebra

No stress Ward identity, conservation of the stress tensor,
charge action, nonzero normalization, square, running or gap
hypothesis is used in this direction.
-/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes
open LatticeDag.Xi LatticeDag.WardLabels LatticeDag.Charges LatticeDag.NameList
open LatticeDag.RingSplit.FreeModel (freeM)
namespace SectorGap.ReverseWard

variable {P : Programme} {E : Euclid P} {n : Names}

theorem read_price {s : Selection P.R} {o : Ops} {G : Points} {M : Mixture}
    (H : Dipole.Model s.S G o M) (h : HasNames n M) :
    price s o n ↔ Dipole.fits o n M ∧ ∃ b, ∀ V, At M.T V b :=
  (exact_price H n).trans (and_congr Iff.rfl (all_weights H.built h))

theorem recover (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (words : LatticeDag.Xi.SeparatedWords P E) (ward : EuclideanWard P)
    (mir : Action.MirrorNames P) (named : Named P n) (d : Action.NameDims n)
    (fr : ChargeSquare.RotationComparison P)
    (p : ∀ s, EnergyZero (P.limit s).T → price s (E.o s) n) :
    StressWard P ∧ CurrentSpinHalf P ∧ Action.HalfMultiplet P := by
  have v (s) (e : EnergyZero (P.limit s).T) :=
    (read_price (P := P) (s := s) ⟨built l c ch s,l.points s,l.rot s,l.refl s,l.trans s⟩
      (named s)).mp (p s e)
  have a := (Dipole.both l c ch named d fr).mpr fun s e => (v s e).1
  refine ⟨?_,a⟩
  have cs := ChargeSquare.current_spin l c ch mir a.1
  have sp := chargeSpin_of_ward l c ch words ward cs
  intro s onto en q e ω hq he hω
  have L := local_of_limit l c ch words s hq he hω
  obtain ⟨b,hb⟩ := (v s en).2
  exact stress L (ward s onto en q e ω hq he hω) (cs s en) (sp s en) fun V => ⟨b,hb V⟩

end SectorGap.ReverseWard

#print axioms SectorGap.ReverseWard.read_price
#print axioms SectorGap.ReverseWard.recover
