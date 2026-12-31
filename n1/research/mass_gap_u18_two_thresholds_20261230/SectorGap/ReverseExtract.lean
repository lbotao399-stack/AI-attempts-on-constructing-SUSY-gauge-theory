import SectorGap.ReverseRecover

/-!
# Necessity on the chosen programme

Only this direction invokes positivity of the charge scale.
Start from the stress identity already in the previous inputs,
use #2414 and the short-distance frame, then choose the inverse
scale in every table. This supplies a common coefficient without
introducing it as a regulator parameter.
-/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes
open LatticeDag.Xi LatticeDag.WardLabels LatticeDag.Charges LatticeDag.NameList
open LatticeDag.RingSplit.FreeModel (freeM)
namespace SectorGap.ReverseWard

variable {P : Programme} {E : Euclid P} {n : Names}
open LatticeDag.Action LatticeDag.Decay

theorem extract (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (words : LatticeDag.Xi.SeparatedWords P E) (odd : Energy.OddCurrents P)
    (ward : EuclideanWard P) (mir : Action.MirrorNames P)
    (named : Named P n) (d : NameDims n) (sup : Supplied P)
    (fr : RingSplit.ShortDistanceFrame freeM P)
    (st : StressWard P) (spin : CurrentSpinHalf P) (half : HalfMultiplet P) :
    ∀ s, EnergyZero (P.limit s).T → price s (E.o s) n := by
  have real := WardReal.wardAtRealTime
  have closed := Recon.chargesFromLabels
  have tc := Recon.totalFromCharge
  have rot := ChargeSquare.rotation_part fr
  have sq := ChargeSquare.original l c ch words odd ward real named closed tc d mir sup st spin half rot
  have cons := currentConserved_of_ward l c ch words ward st
  obtain ⟨cc,cv,_⟩ := multiplet_of_half l c ch words odd cons ward real named d half mir sup
  have cs := ChargeSquare.current_spin l c ch mir spin
  have sp := chargeSpin_of_ward l c ch words ward cs
  have star := currentStar_of_mirror mir
  have sv := starVariation l c ch words odd cons ward real star
  have square : RSquare P := fun s e => square_mirror (mir s e) (sp s e) (sv s e)
    (cc s e).R_vector (square_of_half (sp s e) (cc s e).R_vector (sq s e))
  have la := labelAlgebra_of_ward l c ch words ward st cs square cc cv
  have ca : ChargeAction P := fun s e => ChargeSquare.implement l c ch words odd cons ward
    real star closed tc sup sp s e (la s e).mixed
  have act := LatticeOpen.chargesAct l c ch Suppliers.small.facts fr
  intro s e
  have ha := a_pos_of_act l c ch sp ca la act s e
  apply (read_price (P := P) (s := s)
    ⟨built l c ch s,l.points s,l.rot s,l.refl s,l.trans s⟩ (named s)).mpr
  exact ⟨(Dipole.both l c ch named d rot).mp ⟨spin,half⟩ s e,
    _,necessary ha.ne' (cv s e) (la s e).mixed⟩

end SectorGap.ReverseWard

#print axioms SectorGap.ReverseWard.extract
