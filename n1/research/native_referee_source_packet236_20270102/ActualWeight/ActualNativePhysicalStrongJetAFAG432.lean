import ActualNativePhysicalStrongJetBasic432
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable (n m:ℕ)[NeZero n][NeZero m](Read:Type)
variable (S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read)
variable (f':ActualOldNativeSpinSite432 n→NativeSite m)(g':ActualOldNativeSpinSite432 m→NativeSite m)
variable (s':Read→NativeSite m)(a':ℝ)
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _

theorem actualNativePhysicalAFStrengthenedJet432(u:ActualNativePhysicalPathReach432 S f' g' s' a')
    (P:ActualNativeCommonPathJetEnvelope432 S)(ν:ℝ)(b:ActualNativeJetTriple432)(z:ℂ)
    (hu:ActualNativePhysicalStrongJetBudget432 u P ν b):
    ActualNativePhysicalStrongJetBudget432 (@actualNativePhysicalAFReach432 n m inferInstance Read S f' g' s' a' u z) (actualNativeAFEnvelope432 (n:=n) (m:=m) S P z) ν
      (ActualNativeJetTriple432.one.add (b.scale (Complex.exp (z/2)))):=by
  have hh:ActualNativePathJetBudgetTriple432 (actualNativePhysicalStrongWeight432 (m0:=m) u ν)
    (actualNativeStrengthenedCommonEnvelope432 S P (fun i j p=>(u.len i j p:ℝ)) ν) b:=hu
  let S':=actualNativePhysicalStrongWeight432 (m0:=m) u ν
  let P':=actualNativeStrengthenedCommonEnvelope432 S P (fun i j p=>(u.len i j p:ℝ)) ν
  have h:=@ActualNativePathJetBudgetTriple432.AF n m inferInstance inferInstance Read S' P' b hh z
  unfold ActualNativePhysicalStrongJetBudget432
  constructor
  · convert h.value using 1
    unfold actualNativePhysicalStrongWeight432 actualNativeStrengthenedWeight432 actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualOldNativeColorAF432
    congr 1
    funext i j p
    cases i <;> simp [S',actualNativePhysicalStrongWeight432,actualNativeStrengthenedWeight432,actualNativePhysicalAFReach432,ActualCountableColorPath.adj]
  · convert h.first using 1
    unfold actualNativePhysicalStrongWeight432 actualNativeStrengthenedWeight432 actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualOldNativeColorAF432
    congr 1
    funext i j p
    cases i <;> simp [S',actualNativePhysicalStrongWeight432,actualNativeStrengthenedWeight432,actualNativePhysicalAFReach432,ActualCountableColorPath.adj]
  · convert h.second using 1
    unfold actualNativePhysicalStrongWeight432 actualNativeStrengthenedWeight432 actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualOldNativeColorAF432
    congr 1
    funext i j p
    cases i <;> simp [S',actualNativePhysicalStrongWeight432,actualNativeStrengthenedWeight432,actualNativePhysicalAFReach432,ActualCountableColorPath.adj]
theorem actualNativePhysicalAGStrengthenedJet432(u:ActualNativePhysicalPathReach432 S f' g' s' a')
    (P:ActualNativeCommonPathJetEnvelope432 S)(ν:ℝ)(b:ActualNativeJetTriple432)(z:ℂ)
    (hu:ActualNativePhysicalStrongJetBudget432 u P ν b):
    ActualNativePhysicalStrongJetBudget432 (@actualNativePhysicalAGReach432 n m inferInstance Read S f' g' s' a' u z) (actualNativeAGEnvelope432 (n:=n) (m:=m) S P z) ν
      ((b.scale (Complex.exp (z/2))).add ActualNativeJetTriple432.one):=by
  have hh:ActualNativePathJetBudgetTriple432 (actualNativePhysicalStrongWeight432 (m0:=m) u ν)
    (actualNativeStrengthenedCommonEnvelope432 S P (fun i j p=>(u.len i j p:ℝ)) ν) b:=hu
  let S':=actualNativePhysicalStrongWeight432 (m0:=m) u ν
  let P':=actualNativeStrengthenedCommonEnvelope432 S P (fun i j p=>(u.len i j p:ℝ)) ν
  have h:=@ActualNativePathJetBudgetTriple432.AG n m inferInstance inferInstance Read S' P' b hh z
  unfold ActualNativePhysicalStrongJetBudget432
  constructor
  · convert h.value using 1
    unfold actualNativePhysicalStrongWeight432 actualNativeStrengthenedWeight432 actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualOldNativeColorAG432
    congr 1
    funext i j p
    cases i <;> simp [S',actualNativePhysicalStrongWeight432,actualNativeStrengthenedWeight432,actualNativePhysicalAGReach432]
  · convert h.first using 1
    unfold actualNativePhysicalStrongWeight432 actualNativeStrengthenedWeight432 actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualOldNativeColorAG432
    congr 1
    funext i j p
    cases i <;> simp [S',actualNativePhysicalStrongWeight432,actualNativeStrengthenedWeight432,actualNativePhysicalAGReach432]
  · convert h.second using 1
    unfold actualNativePhysicalStrongWeight432 actualNativeStrengthenedWeight432 actualNativePathEnvelopePriceBank432 actualNativePathWithCoeff432 actualOldNativeColorAG432
    congr 1
    funext i j p
    cases i <;> simp [S',actualNativePhysicalStrongWeight432,actualNativeStrengthenedWeight432,actualNativePhysicalAGReach432]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalAFStrengthenedJet432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalAGStrengthenedJet432
