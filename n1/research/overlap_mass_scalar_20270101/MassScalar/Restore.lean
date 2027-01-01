import MassScalar.Static
import MassScalar.Translate
import MassScalar.Early
import MassScalar.Derivative
import ChargedWave.Finish

/-! Restore both transformation laws for the same theory and the same coefficients.
Neither the input current equations nor the construction of the auxiliary sectors below requires either law. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open LatticeDag.Construct LatticeOpen
namespace MassScalar

variable {P : Programme} {E : Euclid P} {n : Names}
  {D : BoundsSplit.Notes P.tr} {X : Xi.Auxiliary P}

theorem restore (choice : Energy.Choice P.tr) (box : Energy.BoxFlux P n)
    (ren : OneMap.Renorm X D) (li : ListConditions n)
    (adj : AdjointIsReflection E D) (l : LatticeFacts P E)
    (ch : Chosen P E) (named : Named P n) (sup : Action.Supplied P)
    (w : FixedWords.Readings P E) (rot : LatticeRotations E)
    (curr : QuarterCurrent n) (stress : StressWard P)
    (fr : ShortDistanceFrame freeM P) (sectors : SectorFreeLimit P)
    (half : LocalMultiplet P) : Action.HalfMultiplet P := by
  have cl := LatticeOpen.closed
  have sm := LatticeOpen.small
  have c := cl.closed
  have pa := OneMap.parityOfLabels_of_covariant l c ch w.words ren.fields
  have mir := mirrorNames_of_list l c ch adj ren named li.mirror.toMirrorNames
  have act := LatticeOpen.chargesAct l c ch sm.facts fr
  have spin := spin_of_reduced l c ch named li.dims half rot curr fr
  obtain ⟨cv, cs, sp, la, su⟩ := early_algebra l c ch w.words w.odd w.ward cl.wardReal named
    sm.charges sm.total li.dims mir sup stress spin half pa act fr
  have cons := currentConserved_of_ward l c ch w.words w.ward stress
  have one := ChargeWitness.chargeWitness_of_ward l c ch w.words w.odd cons cl.wardReal w.ward
  have en := Energy.vacuumEnergyZero_of_leaves choice named box w.odd cl.real w.words l c ch
  have fe := LatticeOpen.equations_of_frame l c ch fr en (lorentzRestored_of_leaves l c ch)
  have v := cl.vacua
  have decomp := Sectors.disintegration_of_leaves v.lorentz v.central v.fibres v.charges v.vacuum
  intro s e
  have B := built l c ch s
  obtain ⟨a,r,h⟩ := half s e
  obtain ⟨F,f,-,-⟩ := fr s e B.rotations
  refine ⟨a, r, phi_scalar rot s B named li.name li.dims.φ f, ?_, h.chiral, h.δR, h.J_trace, h.δbJ⟩
  have ev := fun μ => level_even (E := E) pa s B ((dims_of_names B (named s) li.dims).2.1 μ)
  have st := translates B.fields B.locality (su s e).2 (cs s e) (sp s e) (cv s e) ev (su s e).1.a_pos (one s e)
  obtain ⟨D',hd⟩ := decomp _ B.spaces B.rotations (su s e).1
    ⟨B.fields, B.locality, B.relativity, (su s e).2, st⟩
  have sv := starVariation l c ch w.words w.odd cons w.ward cl.wardReal (currentStar_of_mirror mir) s e
  intro A C i j
  apply sub_eq_zero.mp
  refine no_static l c ch fe sectors s e D' hd (defect (P.limit s).T A C i j)
    (stationary (cs s e) (cv s e) (sp s e) (mir s e) sv ?_ (la s e) (su s e).1.a_pos A C i j)
  intro U W V
  obtain ⟨V,rfl⟩ := B.onto V
  rw [B.rot, B.star, B.star, B.rot]
  exact (null_iff B _ _).1 ((l.rot s).star_rot (conjM W) (conjM U) U W
    (by ext; simp [conjM]) (by ext; simp [conjM]) V)

end MassScalar

#print axioms MassScalar.restore
