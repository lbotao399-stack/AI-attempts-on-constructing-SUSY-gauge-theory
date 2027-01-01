import ActualOldNativeAllChannelGeneratedSelectors432
/-! The literal original selected affine support is fixed under the
external coarse field variation. The Borel chosen shared table changes
only its coordinate logs; complete protected noise reads are the same
registered root/lift/axis geometry. No numerical gate reconstructed
from a varying coefficient. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {Seed:Type}[Fintype Seed]

theorem actualOldNativeAffinePhysicalNoisePotentialFixed432
    (V V':Config M.val)(h:H)(e:Link M.val):
    actualOldNativeAffinePhysicalNoisePotential432 (hNM:=hNM) T V h e=
    actualOldNativeAffinePhysicalNoisePotential432 (hNM:=hNM) T V' h e:=by
  simp only [actualOldNativeAffinePhysicalNoisePotential432,actualOldNativeAffineChosenBond432,
    actualFirstSharedSiteBondRecord432,actualOldNativeAffineChosenTable432,actualOldNativeSameBorelSharedTable432]

theorem actualOldNativeAffineSelectNoiseFixed432
    (V V':Config M.val)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (h:H)(e:Link M.val):
    actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree h e=
    actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V' sites r tree h e:=by
  unfold actualOldNativeAffineSelectNoise432
  have he:actualOldNativeAffinePhysicalNoisePotential432 (hNM:=hNM) T V h=
      actualOldNativeAffinePhysicalNoisePotential432 (hNM:=hNM) T V' h:=
    funext (fun e=>actualOldNativeAffinePhysicalNoisePotentialFixed432 (hNM:=hNM) T V V' h e)
  rw [he]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffinePhysicalNoisePotentialFixed432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSelectNoiseFixed432
