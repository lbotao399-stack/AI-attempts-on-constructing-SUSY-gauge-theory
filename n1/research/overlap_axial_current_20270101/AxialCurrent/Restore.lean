import AxialCurrent.Recovery
import AxialCurrent.Early
import TraceSpin.Restore

/-! Restore the three identities without the trace equation or either transformation law as input. The reverse projection uses only existing name dimensions on the built mixture. -/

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
open TraceSpin
open LatticeDag.Construct LatticeOpen
namespace AxialCurrent

variable {P : Programme} {E : Euclid P} {n : Names}
  {D : BoundsSplit.Notes P.tr} {X : Xi.Auxiliary P}

theorem forget (l : LatticeFacts P E) (ch : Chosen P E)
    (named : Named P n) (dims : NameDims n) (h : ThreeMultiplet P) : TwoMultiplet P := by
  intro s e
  obtain ⟨a,r,t⟩ := h s e
  obtain ⟨u,v,d⟩ := dims_of_names (built l LatticeOpen.closed.closed ch s) (named s) dims
  exact ⟨degree t u.2 v d,a,t.chiral,t.δbJ⟩

theorem restore (ren : OneMap.Renorm X D) (li : ListConditions n)
    (adj : AdjointIsReflection E D) (l : LatticeFacts P E)
    (ch : Chosen P E) (named : Named P n) (sup : ∀ t, (∃ Q Qb, ChargeActionT (withQ (P.limit t).T Q Qb)) → ChargeActionT (P.limit t).T)
    (w : FixedWords.Readings P E) (rot : LatticeRotations E)
    (curr : QuarterCurrent n) (stress : StressWard P)
    (fr : ShortDistanceFrame freeM P)
    (pair : ChargedWave.Pair P n) (half : TwoMultiplet P) : ThreeMultiplet P := by
  have cl := LatticeOpen.closed
  have sm := LatticeOpen.small
  have c := cl.closed
  have mir := mirrorNames_of_list l c ch adj ren named li.mirror.toMirrorNames
  have act := LatticeOpen.chargesAct l c ch sm.facts fr
  have rotations := ChargeSquare.rotation_part fr
  have dim (s) (e) := (half s e).1
  have spin := ChargeSquare.spin_from_rotations rot (built l c ch) named curr dim rotations
  have cs := ChargeSquare.current_spin l c ch mir spin
  have sp := chargeSpin_of_ward l c ch w.words w.ward cs
  have cons := currentConserved_of_ward l c ch w.words w.ward stress
  intro s e
  have B := built l c ch s
  obtain ⟨low,a,h⟩ := half s e
  obtain ⟨F,f,-,-⟩ := fr s e B.rotations
  obtain ⟨ca,al,-⟩ := early l ch named li.dims mir sup w rot curr stress rotations dim s e
    (a := a) h.δbJ
  have sc := MassScalar.phi_scalar rot s B named li.name li.dims.φ f
  have refl := reflected_scalar l c ch mir s e sc
  obtain ⟨u,v,d⟩ := dims_of_names B (named s) li.dims
  have ss (V) : (P.limit s).T.star ((P.limit s).T.star V) = V := by
    obtain ⟨V,rfl⟩ := B.onto V
    rw [B.star,B.star]
    exact (null_iff B _ _).1 ((l.refl s).star_star V)
  have sv := starVariation l c ch w.words w.odd cons w.ward cl.wardReal (currentStar_of_mirror mir) s e
  have x : (P.limit s).T.par (P.limit s).T.φ = (P.limit s).T.φ := sc _
  have y : (P.limit s).T.par (P.limit s).T.φb = (P.limit s).T.φb := refl _
  exact ⟨a,recover_first f (orbit_zero (l.points s) (l.rot s) B) B.fields B.relativity
    (mixtureInjective_of_leaves l c ch s) (cs s e) (sp s e) (mir s e) ss
    (par_star_of_built (l.rot s) B) sv (act s e) x y refl
    (plane_moves l c ch w.words named pair s e x y) u.2 v d ca al low h⟩

end AxialCurrent

#print axioms AxialCurrent.forget
#print axioms AxialCurrent.restore
