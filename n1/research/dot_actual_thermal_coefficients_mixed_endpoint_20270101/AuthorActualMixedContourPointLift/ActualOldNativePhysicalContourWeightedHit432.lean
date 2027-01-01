import ActualOldNativePhysicalEndpointMass432
import ActualOldNativeWeakPhysicalGeometry432
import ActualOldNativeSamePhysicalRows432
/-! Actual coarse-output metric transfer for every literal lifted
endpoint, before summation. Retain all actual signed lifts and
their finite endpoint fibers, no bounding by total site count. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
local instance (p:Prop):Decidable p:=Classical.propDecidable p

theorem actualOldNativeContourWeightedHit432(ρ d:ℝ)(hρ:0≤ρ)
    (H:LiftVector→ℝ)(h0:∀z,0≤H z)(hs:Summable H)
    (hS:Summable (fun z=>H z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ))))
    (hit:LiftVector→Prop)(hd:∀z,hit z→d≤(actualOrdinaryEllCoverLength432 z:ℝ)):
    Real.exp (ρ*d)*(∑'z:LiftVector,if hit z then H z else 0)≤
      ∑'z:LiftVector,if hit z then H z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ)) else 0:=by
  classical
  let Q:LiftVector→ℝ:=fun z=>if hit z then H z else 0
  let Q':LiftVector→ℝ:=fun z=>if hit z then H z*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ)) else 0
  have hQ:Summable Q:=Summable.of_nonneg_of_le
    (fun z=>by dsimp [Q];split <;> simp_all) (fun z=>by dsimp [Q];split <;> simp_all) hs
  have hQ':Summable Q':=Summable.of_nonneg_of_le
    (fun z=>by
      dsimp [Q']
      split
      · exact mul_nonneg (h0 z) (Real.exp_nonneg _)
      · exact le_rfl)
    (fun z=>by
      dsimp [Q']
      split
      · exact le_rfl
      · exact mul_nonneg (h0 z) (Real.exp_nonneg _)) hS
  change Real.exp (ρ*d)*(∑'z,Q z)≤∑'z,Q' z
  rw [←tsum_mul_left]
  exact (hQ.mul_left _).tsum_le_tsum (fun z=>by
    dsimp [Q,Q']
    by_cases hh:hit z
    · simp only [hh,if_true]
      rw [mul_comm (Real.exp (ρ*d))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hd z hh) hρ)) (h0 z)
    · simp [hh]) hQ'

theorem actualOldNativeSameContourHitReach432{n:ℕ}[NeZero n](x y:XuGap.ActualFiniteSU2OverlapU01.Site n)(z:LiftVector)
    (hh:endSigned x (canonicalRoute z)=y):
    nativeSupDist (toNativeSite x) (toNativeSite y)≤actualOrdinaryEllCoverLength432 z:=by
  rw [←hh]
  simpa [actualOldNativeContourLengthEq432] using actualOldNativeWeakEndpointRadius432 x (canonicalRoute z)

theorem actualOldNativeMixedContourHitReach432{m:ℕ}[NeZero m]
    (x:NativeSite m)(y:XuGap.ActualFiniteSU2OverlapU01.Site m)(z:LiftVector)(hh:registeredCellHit x z y):
    nativeSupDist x (toNativeSite y)≤actualOrdinaryEllCoverLength432 z:=by
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨z,funext hh,fun i=>?_⟩
  have h:(z i).natAbs≤actualOrdinaryEllCoverLength432 z:=
    Finset.single_le_sum (f:=fun i:Fin 4=>(z i).natAbs) (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
  rw [←Int.natCast_natAbs]
  exact_mod_cast h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeContourWeightedHit432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameContourHitReach432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMixedContourHitReach432
