import Step05ActualNativeCoarseRelativeTranslation432
import Step05ActualNativeWeightedPinnedCoverLimit432

/-! The shifted genuine coarse anchor of the original mesh is merely
a common periodic translation. Finite numbered absolute mass in
relative coordinates is thus the same anchored tensor pin mass. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable {R:Type}[Fintype R]
variable {m:ℕ}[NeZero m]
local instance translatedMassMetric:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
local notation "J"=>RawTopNativePhysicalJetSlot432 m
variable {k:ℕ}

def rawTopNativeTranslatedAnchoredCoefficient432(t:NativeSite m)(q0:J)(T:R→(Fin (k+1)→J)→ℝ)
    (q:Fin k→J):ℝ:=
  rawTopNativeSymRootedCoefficient432 T
    (Fin.snoc (fun i=>rawTopNativeTranslateCoarseSlot432 t (q i)) (rawTopNativeTranslateCoarseSlot432 t q0))

theorem rawTopNativeTranslatedAnchoredMass432(r0:R→NativeSite m)(ρ:ℝ)(hρ:0≤ρ)
    (T:R→(Fin (k+1)→J)→ℝ)(B:ℝ)
    (hPin:∀s:Fin (k+1),∀a:J,rawTopNativePinnedTensorMass432 r0 (fun q:J=>toNativeSite q.1.1) ((((k+1:ℕ):ℝ)+1)*ρ) T s a≤B)
    (t:NativeSite m)(q0:J)(h0:toNativeSite q0.1.1=toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=m) 0)):
    (∑q:Fin k→J,rawTopNativePhysicalRelativeWeight432 ρ q*|rawTopNativeTranslatedAnchoredCoefficient432 t q0 T q|)≤B:=by
  let E:=rawTopNativeTranslateCoarseSlot432 t
  let e:(Fin k→J)≃(Fin k→J):={
    toFun q:=fun i=>E (q i)
    invFun q:=fun i=>E.symm (q i)
    left_inv q:=by funext i;simp
    right_inv q:=by funext i;simp }
  have he(q:Fin k→J):
      rawTopNativePhysicalRelativeWeight432 ρ q*|rawTopNativeTranslatedAnchoredCoefficient432 t q0 T q|=
      |rawTopNativeSymRootedCoefficient432 T (Fin.snoc (e q) (E q0))| *
        ∏i:Fin k,Real.exp (ρ*dist (toNativeSite (E q0).1.1) (toNativeSite ((e q) i).1.1)):=by
    unfold rawTopNativePhysicalRelativeWeight432 rawTopNativeTranslatedAnchoredCoefficient432
    change (∏i:Fin k,Real.exp (ρ*dist (toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=m) 0)) (toNativeSite (q i).1.1))) *
      |rawTopNativeSymRootedCoefficient432 T (Fin.snoc (e q) (E q0))|=_
    rw [←h0,mul_comm]
    apply congrArg (fun z:ℝ=>|rawTopNativeSymRootedCoefficient432 T (Fin.snoc (e q) (E q0))| * z)
    apply Finset.prod_congr rfl
    intro i _
    change Real.exp (ρ*dist (toNativeSite q0.1.1) (toNativeSite (q i).1.1))=
      Real.exp (ρ*dist (toNativeSite (E q0).1.1) (toNativeSite (E (q i)).1.1))
    simp only [E,rawTopNativeTranslateCoarseSlotAnchor432,rawTopNativeCoarseSupTranslate432]
  rw [Fintype.sum_equiv e _ (fun p=>
    |rawTopNativeSymRootedCoefficient432 T (Fin.snoc p (E q0))| *
      ∏i:Fin k,Real.exp (ρ*dist (toNativeSite (E q0).1.1) (toNativeSite (p i).1.1))) he]
  exact rawTopNativeSymRootedAnchoredMass432 r0 (fun q:J=>toNativeSite q.1.1) ρ hρ T B hPin (E q0)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTranslatedAnchoredMass432
