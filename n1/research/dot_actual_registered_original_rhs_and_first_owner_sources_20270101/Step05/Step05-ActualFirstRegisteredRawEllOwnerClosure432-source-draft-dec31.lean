import Step05ActualFirstSignedPhysicalParentRadius432
import Step05ActualFirstSignedStrongSeedIncident432
import ActualFirstReferenceFineAffineStructuralPotential432
import ActualOldNativeCenteredForestCore432

/-! Actual registered first raw ell_R, not copied ell nor an
abstract matrix. Original finite canonical lift roster binds
the exact evaluator already in registeredFirstInput. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
(hNM:N.val=L*M.val)(h:ActualFirstSignedChannel432)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "RF" => RegisteredFace(N*2).val
local notation "Ph" => fun x=>compoundNativeParent N M L cutN
  (actualFirstSignedFineSiteAt432 N h (cutN+1) (siteEquiv (N*2) cutF x))

/-- Direct source: same raw U selected in the signed channel,
and actual hard fine ell symbol. Ubar, W, Q are true other
arguments to the same registered physical Input, not substituted
for the input-field transport in ell. -/
theorem actualFirstRegisteredRawEllOwnerRadius432
    (hc:ActualHardRowConstants)(sc:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(U Ubar:Config (N*2).val)(W:Config M.val)
    (Q:RegisteredBond M.val→SU2)(R:ℕ)(r:ℝ)(hR:(R:ℝ)≤r/100000)(hr:0≤r)
    (p q:RF)(a b:Fin 3)
    (hne:(registeredFirstInput N M hc sc step v cutF cutN U Ubar W Q R).ell (p,a) (q,b)≠0):
    dist (Ph p.1) (Ph q.1)≤r/50:=by
  classical
  have hq:q∈actualFirstKeptEllEndpoints432 R p:=by
    by_contra hn
    apply hne
    exact actualFirstKeptEllOutside432
      (restrictActualRealMomentum (actualHardFineEllPhysical hc)) U R p q a b hn
  unfold actualFirstKeptEllEndpoints432 at hq
  obtain ⟨d,hl,he⟩:=(Finset.mem_filter.mp hq).2
  have hh:=actualFirstSignedPhysicalParentPathRadius432 L cutF cutN hNM h p.1
    (canonicalRoute (boundedLiftVector R d))
  rw [he] at hh
  have hl':((canonicalRoute (boundedLiftVector R d)).length:ℝ)≤(R:ℝ):=by exact_mod_cast hl
  linarith

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRegisteredRawEllOwnerRadius432
