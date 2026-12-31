import TraceSpin.Algebra
import TraceSpin.Support
import TraceSpin.Separation
import TraceSpin.Invariant
import MassScalar.Restore

/-! Recover the original trace equation on every selected zero-energy theory, for the very witnesses carried by the three remaining equations. -/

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
namespace TraceSpin

variable {P : Programme} {E : Euclid P} {n : Names}
  {D : BoundsSplit.Notes P.tr} {X : Xi.Auxiliary P}

theorem forget (h : MassScalar.LocalMultiplet P) : ThreeMultiplet P := by
  intro s e
  obtain ⟨a,r,u⟩ := h s e
  exact ⟨a,r,u.chiral,u.δR,u.δbJ⟩

theorem restore (ren : OneMap.Renorm X D) (li : ListConditions n)
    (adj : AdjointIsReflection E D) (l : LatticeFacts P E)
    (ch : Chosen P E) (named : Named P n) (sup : ∀ t, (∃ Q Qb, ChargeActionT (withQ (P.limit t).T Q Qb)) → ChargeActionT (P.limit t).T)
    (w : FixedWords.Readings P E) (rot : LatticeRotations E)
    (curr : QuarterCurrent n) (stress : StressWard P)
    (fr : ShortDistanceFrame freeM P)
    (half : ThreeMultiplet P) : MassScalar.LocalMultiplet P := by
  have cl := LatticeOpen.closed
  have sm := LatticeOpen.small
  have c := cl.closed
  have mir := mirrorNames_of_list l c ch adj ren named li.mirror.toMirrorNames
  have spin := spin_half l c ch named li.dims half rot curr fr
  have cs := ChargeSquare.current_spin l c ch mir spin
  have sp := chargeSpin_of_ward l c ch w.words w.ward cs
  have cons := currentConserved_of_ward l c ch w.words w.ward stress
  intro s e
  have B := built l c ch s
  obtain ⟨a,r,h⟩ := half s e
  obtain ⟨F,f,-,-⟩ := fr s e B.rotations
  obtain ⟨ca,al,der⟩ := early l c ch w.words w.odd cons w.ward cl.wardReal mir
    sm.charges sm.total sup named li.dims stress cs sp s e f h
  have sc := MassScalar.phi_scalar rot s B named li.name li.dims.φ f
  have law := residual_spin r (cs s e) (sp s e) (reflected_scalar l c ch mir s e sc)
  obtain ⟨u,v,d⟩ := dims_of_names B (named s) li.dims
  have m := degree h u.2 v d
  have lev : residual (P.limit s).T r 1 ∈ (P.limit s).T.dim 7 := by
    refine sub_mem (sub_mem ?_ ?_) (Submodule.smul_mem _ _ (d 1 6 _ u.2).2)
    · exact LatticeDag.Charges.bi_mem _ (fun μ => m μ 0) _ _
    · exact LatticeDag.Charges.bi_mem _ (fun μ => m μ 1) _ _
  obtain ⟨x,-,fixed,dx,detect⟩ := exact_dot f B.rotations (sp s e) law lev
  have zero := silent_top h al ⟨(sp s e).spin,(sp s e).spinb⟩ ca der (cons s e).1 x fixed dx
  have vanish : top (P.limit s).T x = 0 := orbit_zero (l.points s) (l.rot s) B _ zero
  refine ⟨a,r,h.chiral,h.δR,?_,h.δbJ⟩
  apply trace_of_zero (T := (P.limit s).T) (r := r)
  exact detect (by rw [dx]; exact vanish)

end TraceSpin

#print axioms TraceSpin.forget
#print axioms TraceSpin.restore
