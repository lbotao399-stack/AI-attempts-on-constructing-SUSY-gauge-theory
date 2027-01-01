import ActualOldNativeWeakPathMoment432
import ActualOldNativePathWeakAdjoint432
import ActualOldNativeRegisteredMfMatrixMajorant432
import ActualOldContourRateCoreUnified432

/-! Actual registered same-level and mixed rows versus literal
uncut flat rows. Every retained short coefficient is compared
along its own stored route, not by abstract matrix norm. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def actualOldNativeWeakProfile432(η K A B δ:ℝ)(r:ℕ)(z:LiftVector):ℝ:=
  2*K*(δ*(2*A/η+B)+Real.exp (-(η/2)*((r:ℝ)-B)/A))*
    Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))

theorem actualOldNativeExponentialLiftSummable432(η K:ℝ)(hη:0<η):
    Summable (fun z:LiftVector=>K*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
  have he:(fun z:LiftVector=>Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))=
      (fun z:LiftVector=>(Real.exp (-η))^actualOrdinaryEllCoverLength432 z):=by
    funext z
    rw [←Real.exp_nat_mul]
    congr 1;ring
  have h:=actualA0FixedLiftMassSummable432 η hη
  exact h.mul_left K

theorem actualOldNativeWeakProfileSummable432(η K A B δ:ℝ)(r:ℕ)(hη:0<η):
    Summable (actualOldNativeWeakProfile432 η K A B δ r):=
  actualOldNativeExponentialLiftSummable432 (η/2) _ (by positivity)

theorem actualOldNativeActualWeakSameEntry432 {n:ℕ}[NeZero n]{A B:Type}
    (F:FlatSymbol A B)(U:Config n)(R r:ℕ)(hr:r≤R)(δ η K:ℝ)
    (hδ:0≤δ)(hη:0<η)(hK:0≤K)
    (x y:Site n)(a:A)(b:B)(ca cb:Fin 3)
    (hc:∀z,|actualPhysicalFourierCoefficient F z a b|≤
      K*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))
    (hWeak:∀z,endSigned x (canonicalRoute z)=y→(canonicalRoute z).length≤r→
      ∀e∈actualRouteReads x (canonicalRoute z),chord (U e)≤δ):
    |actualCanonicalGaugeCoefficient F U R x y a b ca cb-
      actualOldUncutFlatCanonical432 F x y a b ca cb|≤
      ∑'z:LiftVector,if endSigned x (canonicalRoute z)=y then actualOldNativeWeakProfile432 η K 1 0 δ r z else 0:=by
  let c:=fun z=>actualPhysicalFourierCoefficient F z a b
  let hit:=fun z=>endSigned x (canonicalRoute z)=y
  have hC:Summable (fun z=>|c z|):=Summable.of_nonneg_of_le (fun _=>abs_nonneg _) hc
    (actualOldNativeExponentialLiftSummable432 η K hη)
  have hLen:∀z,((canonicalRoute z).length:ℝ)≤1*(actualOrdinaryEllCoverLength432 z:ℝ)+0:=by
    intro z;rw [canonicalRoute_length];simp [actualOrdinaryEllCoverLength432]
  have hW:=actualOldNativeWeakPathMoment432 c canonicalRoute η K 1 0 δ r hη hK (by norm_num) (by norm_num) hδ hc hLen
  have hEntry:=actualOldNativeWeakCutEntry432 U x R r hr δ hδ c canonicalRoute hit ca cb
    (actualOldNativeCanonicalShortLiftRange432 R) hC hW.1
    (fun z hz hs=>actualOldNativePathWeakAdjoint432 U x (canonicalRoute z) δ hδ (hWeak z hz hs) ca cb)
  have hs:Summable (fun z=>if hit z then actualOldNativeWeakPathDiffPrice432 c canonicalRoute r δ z else 0):=
    Summable.of_nonneg_of_le (fun z=>by split <;> simp [actualOldNativeWeakPathDiffPrice432];split <;> positivity)
      (fun z=>by split <;> simp [actualOldNativeWeakPathDiffPrice432];split <;> positivity) hW.1
  have hp:∀z,0≤actualOldNativeWeakProfile432 η K 1 0 δ r z:=by intro z;unfold actualOldNativeWeakProfile432;positivity
  have hP:Summable (fun z=>if hit z then actualOldNativeWeakProfile432 η K 1 0 δ r z else 0):=
    Summable.of_nonneg_of_le (fun z=>by split <;> simp_all) (fun z=>by split <;> simp_all)
      (actualOldNativeWeakProfileSummable432 η K 1 0 δ r hη)
  have hpoint:=actualOldNativeWeakPathPointwise432 c canonicalRoute η K 1 0 δ r hη hK (by norm_num) (by norm_num) hδ hc hLen
  have hts:=hs.tsum_le_tsum (fun z=>by split <;> simpa [actualOldNativeWeakProfile432] using hpoint z) hP
  exact hEntry.trans hts

theorem actualOldNativeMixedRouteLength432(step:ActualOrdinaryHistoryStep)(r:MidResidue step.L)(z:LiftVector):
    ((canonicalRoute (registeredMixedDisplacement step.L (actualCenteredMidResidue step.L r) z)).length:ℝ)≤
      (step.L:ℝ)*(actualOrdinaryEllCoverLength432 z:ℝ)+2*step.L:=by
  have hsum:(∑i:Fin 4,((registeredMixedDisplacement step.L (actualCenteredMidResidue step.L r) z) i).natAbs)≤
      ∑i:Fin 4,(step.L*(z i).natAbs+(step.L/2)):=by
    apply Finset.sum_le_sum
    intro i _
    unfold registeredMixedDisplacement
    have hr:((actualCenteredMidResidue step.L r) i).natAbs≤step.L/2:=by
      unfold actualCenteredMidResidue
      have h:=(r i).isLt
      omega
    exact (Int.natAbs_sub_le _ _).trans (by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.add_le_add_left hr _)
  have h: (canonicalRoute (registeredMixedDisplacement step.L (actualCenteredMidResidue step.L r) z)).length≤
      step.L*actualOrdinaryEllCoverLength432 z+2*step.L:=by
    rw [canonicalRoute_length]
    refine hsum.trans ?_
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    norm_num [actualOrdinaryEllCoverLength432]
    omega
  exact_mod_cast h

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldNativeActualWeakMixedEntry432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (Ubar:Config N.val)(R r:ℕ)(hr:r≤R)(δ η K:ℝ)
    (hδ:0≤δ)(hη:0<η)(hK:0≤K)
    (x:Site N.val)(y:Site M.val)(a b:HistDoubledTwo)(ca cb:Fin 3)
    (hc:∀z,actualOldMixedCoeffWeight432 S step row (registeredResidue step.L step.hL x) z a b≤
      K/(step.L:ℝ)^2*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))
    (hWeak:∀z,registeredCellHit (nativeCenteredParent step.L x) z y→
      (canonicalRoute (registeredMixedDisplacement step.L (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z)).length≤r→
      ∀e∈actualRouteReads x (canonicalRoute (registeredMixedDisplacement step.L (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z)),
        chord (Ubar e)≤δ):
    |registeredOrdinaryMf S step row Ubar R x y a b ca cb-
      actualOldUncutFlatMf432 S step row x y a b ca cb|≤
      ∑'z:LiftVector,if registeredCellHit (nativeCenteredParent step.L x) z y then
        actualOldNativeWeakProfile432 η (K/(step.L:ℝ)^2) step.L (2*step.L) δ r z else 0:=by
  classical
  let rr:=registeredResidue step.L step.hL x
  let c:=fun z=>actualPhysicalFourierCoefficient (restrictActualRealMomentum
    (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L rr))) z a b
  let route:=fun z=>canonicalRoute (registeredMixedDisplacement step.L (actualCenteredMidResidue step.L rr) z)
  let hit:=fun z=>registeredCellHit (nativeCenteredParent step.L x) z y
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hRad:∀i,((actualCenteredMidResidue step.L rr) i).natAbs≤step.L/2:=by
    intro i;unfold actualCenteredMidResidue
    have h:=(rr i).isLt;omega
  have hC:Summable (fun z=>|c z|):=Summable.of_nonneg_of_le (fun _=>abs_nonneg _) hc
    (actualOldNativeExponentialLiftSummable432 η _ hη)
  have hLen:=actualOldNativeMixedRouteLength432 step rr
  have hW:=actualOldNativeWeakPathMoment432 c route η (K/(step.L:ℝ)^2) step.L (2*step.L) δ r
    hη (by positivity) hL (by positivity) hδ hc hLen
  have hEntry:=actualOldNativeWeakCutEntry432 Ubar x R r hr δ hδ c route hit ca cb
    (fun z hz=>actualOldNativeMixedShortLiftRange432 step.L R step.hL _ z hRad hz) hC hW.1
    (fun z hz hs=>actualOldNativePathWeakAdjoint432 Ubar x (route z) δ hδ (hWeak z hz hs) ca cb)
  have hs:Summable (fun z=>if hit z then actualOldNativeWeakPathDiffPrice432 c route r δ z else 0):=
    Summable.of_nonneg_of_le (fun z=>by split <;> simp [actualOldNativeWeakPathDiffPrice432];split <;> positivity)
      (fun z=>by split <;> simp [actualOldNativeWeakPathDiffPrice432];split <;> positivity) hW.1
  have hp:∀z,0≤actualOldNativeWeakProfile432 η (K/(step.L:ℝ)^2) step.L (2*step.L) δ r z:=by
    intro z;unfold actualOldNativeWeakProfile432;positivity
  have hP:Summable (fun z=>if hit z then actualOldNativeWeakProfile432 η (K/(step.L:ℝ)^2) step.L (2*step.L) δ r z else 0):=
    Summable.of_nonneg_of_le (fun z=>by split <;> simp_all) (fun z=>by split <;> simp_all)
      (actualOldNativeWeakProfileSummable432 η (K/(step.L:ℝ)^2) step.L (2*step.L) δ r hη)
  have hpoint:=actualOldNativeWeakPathPointwise432 c route η (K/(step.L:ℝ)^2) step.L (2*step.L) δ r
    hη (by positivity) hL (by positivity) hδ hc hLen
  have hts:=hs.tsum_le_tsum (fun z=>by split <;> simpa [actualOldNativeWeakProfile432] using hpoint z) hP
  unfold registeredOrdinaryMf actualOrdinaryMfPhysicalPath actualPrescribedGaugePathCoefficient
  unfold actualOldUncutFlatMf432
  have he:(∑u:Fin 4→Fin (2*R+1),if hit (boundedLiftVector R u) then
      if (route (boundedLiftVector R u)).length≤R then c (boundedLiftVector R u)*gaugeTransportEntry Ubar x (route (boundedLiftVector R u)) ca cb else 0 else 0)=
      ∑u:Fin 4→Fin (2*R+1),if (route (boundedLiftVector R u)).length≤R∧hit (boundedLiftVector R u) then
        c (boundedLiftVector R u)*gaugeTransportEntry Ubar x (route (boundedLiftVector R u)) ca cb else 0:=by
    apply Finset.sum_congr rfl
    intro u _
    by_cases h1:hit (boundedLiftVector R u) <;> by_cases h2:(route (boundedLiftVector R u)).length≤R <;> simp [h1,h2]
  change |(∑u:Fin 4→Fin (2*R+1),if hit (boundedLiftVector R u) then
      if (route (boundedLiftVector R u)).length≤R then c (boundedLiftVector R u)*gaugeTransportEntry Ubar x (route (boundedLiftVector R u)) ca cb else 0 else 0)-
      ∑'z:LiftVector,if hit z then c z*(if ca=cb then 1 else 0) else 0|≤_
  rw [he]
  exact hEntry.trans hts

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActualWeakSameEntry432
#print axioms Step17Source.Occupied.Marked.actualOldNativeActualWeakMixedEntry432
