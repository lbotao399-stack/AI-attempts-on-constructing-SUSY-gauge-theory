import B7ActualOldNoisePotentialRouteRadius432
import ActualOldRegisteredAffineStructuralReads432

/-! Actual old finite selected row physical potential
diameter: fine true canonical ell reached-face roster
or noise true shared two-patch DQ roster. Active and
frozen masks restrict, never create new physical column.
This controls possible shared Gram incidence. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (2*N.val):=⟨by positivity⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (R:ℕ)
local notation "P"=>actualA0NativeStationaryPatchRadius432 step
local notation "Row"=>ActualOldAllChannelInputRow432 N M
local notation "Col"=>ActualOldFineCol432 N.val
variable (hLift:∀(h:ActualFirstSignedChannel432)(x:I)(i:Fin 4),
    |(T.sites h).lift x i|≤(P:ℤ))

def actualOldAffinePotentialDiameterBound432:ℕ:=
  max (4*(R+4)+1) (4*(16*P+2*step.L)+1)

theorem actualOldAffinePotentialPhysicalDiameter432(a:Row)(e q:Link N.val)
    (he:e∈actualOldAffinePotentialPhysical432 T R a)
    (hq:q∈actualOldAffinePotentialPhysical432 T R a):
    nativeSupDist (actualOldOrdinaryMidpoint432 N e) (actualOldOrdinaryMidpoint432 N q)≤
      actualOldAffinePotentialDiameterBound432 (step:=step) R:=by
  rcases a with ⟨h,p|b⟩
  · exact (actualOldFinePotentialPhysicalDiameter432 cutF h R p.1 e q he hq).trans
      (le_max_left _ _)
  · exact (actualOldNoisePotentialPhysicalDiameter432 T hLift h b.1 e q he hq).trans
      (le_max_right _ _)

variable {Seed:Type}[Fintype Seed]
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)

theorem actualOldAffineActivePotentialDiameter432(a:Row)(i j:Col)
    (hi:i∈actualOldAffineActivePotential432 T R sites r tree a)
    (hj:j∈actualOldAffineActivePotential432 T R sites r tree a):
    nativeSupDist (actualOldOrdinaryMidpoint432 N i.1) (actualOldOrdinaryMidpoint432 N j.1)≤
      actualOldAffinePotentialDiameterBound432 (step:=step) R:=by
  have h1:i.1∈actualOldAffinePotentialPhysical432 T R a:=
    (Finset.mem_filter.mp (Finset.mem_product.mp hi).1).1
  have h2:j.1∈actualOldAffinePotentialPhysical432 T R a:=
    (Finset.mem_filter.mp (Finset.mem_product.mp hj).1).1
  exact actualOldAffinePotentialPhysicalDiameter432 T R hLift a i.1 j.1 h1 h2

theorem actualOldAffineFrozenPotentialDiameter432(a:Row)(i:Col)(e:Link N.val)
    (hi:i∈actualOldAffineActivePotential432 T R sites r tree a)
    (he:e∈actualOldAffineFrozenPotential432 T R sites r tree a):
    nativeSupDist (actualOldOrdinaryMidpoint432 N i.1) (actualOldOrdinaryMidpoint432 N e)≤
      actualOldAffinePotentialDiameterBound432 (step:=step) R:=by
  have h1:i.1∈actualOldAffinePotentialPhysical432 T R a:=
    (Finset.mem_filter.mp (Finset.mem_product.mp hi).1).1
  have h2:e∈actualOldAffinePotentialPhysical432 T R a:=(Finset.mem_filter.mp he).1
  exact actualOldAffinePotentialPhysicalDiameter432 T R hLift a i.1 e h1 h2

end
end Step17Source.Occupied.Marked
