import ActualNativePhysicalStrongJetAFAG432
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option autoImplicit false
variable (n m:ℕ)[NeZero n][NeZero m](Read:Type)
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
variable (S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read)
variable (P B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)
variable (H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read)
variable (A:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read)
variable (f:ActualOldNativeSpinSite432 n→NativeSite m)(g:ActualOldNativeSpinSite432 m→NativeSite m)
variable (s:Read→NativeSite m)(a:ℝ)
theorem actualNativePhysicalGramStrengthenedJet432
    (u:ActualNativePhysicalPathReach432 S f g s a)(p:ActualNativePhysicalPathReach432 P f f s a)
    (b:ActualNativePhysicalPathReach432 B f f s a)(h:ActualNativePhysicalPathReach432 H g g s a)
    (sE:ActualNativeCommonPathJetEnvelope432 S)(pE:ActualNativeCommonPathJetEnvelope432 P)
    (bE:ActualNativeCommonPathJetEnvelope432 B)(hE:ActualNativeCommonPathJetEnvelope432 H)
    (ν:ℝ)(st pt bt ht:ActualNativeJetTriple432)(z:ℂ)
    (hs:ActualNativePhysicalStrongJetBudget432 u sE ν st)(hp:ActualNativePhysicalStrongJetBudget432 p pE ν pt)
    (hb:ActualNativePhysicalStrongJetBudget432 b bE ν bt)(hh:ActualNativePhysicalStrongJetBudget432 h hE ν ht):
    ActualNativePhysicalStrongJetBudget432 (actualNativePhysicalGramReach432 (n:=n) (m:=m) u p b h z)
      (actualNativeColorGramEnvelope432 (n:=n) (m:=m) S P B H sE pE bE hE z) ν (actualNativeColorGramJetBudget432 st pt bt ht z):=by
  let hAF:=actualNativePhysicalAFStrengthenedJet432 n m Read S f g s a u sE ν st z hs
  let hAFs:=actualNativePhysicalAFStrengthenedJet432 n m Read S f g s a u sE ν st (star z) hs
  let hRG:=actualNativePhysicalAGStrengthenedJet432 n m Read S f g s a u sE ν st z hs
  let hRGs:=ActualNativePhysicalStrongJetBudget432.adj _ _ _ _ (actualNativePhysicalAGStrengthenedJet432 n m Read S f g s a u sE ν st (star z) hs)
  let hRF:=ActualNativePhysicalStrongJetBudget432.mul _ _ _ _ _ _ _ hAF hb
  let hRFs:=ActualNativePhysicalStrongJetBudget432.adj _ _ _ _ (ActualNativePhysicalStrongJetBudget432.mul _ _ _ _ _ _ _ hAFs hb)
  let hHc:=ActualNativePhysicalStrongJetBudget432.add _ _ _ _ _ _ _
    (ActualNativePhysicalStrongJetBudget432.one g s a ν) (ActualNativePhysicalStrongJetBudget432.scale _ _ _ _ hh (-1))
  exact ActualNativePhysicalStrongJetBudget432.add _ _ _ _ _ _ _
    (ActualNativePhysicalStrongJetBudget432.mul _ _ _ _ _ _ _ (ActualNativePhysicalStrongJetBudget432.mul _ _ _ _ _ _ _ hRF hp) hRFs)
    (ActualNativePhysicalStrongJetBudget432.mul _ _ _ _ _ _ _ (ActualNativePhysicalStrongJetBudget432.mul _ _ _ _ _ _ _ hRG hHc) hRGs)

theorem actualNativePhysicalCompressionProductStrengthenedJet432
    (u:ActualNativePhysicalPathReach432 S f g s a)(p:ActualNativePhysicalPathReach432 P f f s a)
    (b:ActualNativePhysicalPathReach432 B f f s a)(h:ActualNativePhysicalPathReach432 H g g s a)
    (v:ActualNativePhysicalPathReach432 A (actualNativePhysicalCompAnchor432 (n:=n) (m:=m) f g) (actualNativePhysicalCompAnchor432 (n:=n) (m:=m) f g) s a)
    (sE:ActualNativeCommonPathJetEnvelope432 S)(pE:ActualNativeCommonPathJetEnvelope432 P)
    (bE:ActualNativeCommonPathJetEnvelope432 B)(hE:ActualNativeCommonPathJetEnvelope432 H)(aE:ActualNativeCommonPathJetEnvelope432 A)
    (ν:ℝ)(st pt bt ht at':ActualNativeJetTriple432)(z ζ:ℂ)
    (hs:ActualNativePhysicalStrongJetBudget432 u sE ν st)(hp:ActualNativePhysicalStrongJetBudget432 p pE ν pt)
    (hb:ActualNativePhysicalStrongJetBudget432 b bE ν bt)(hh:ActualNativePhysicalStrongJetBudget432 h hE ν ht)
    (ha:ActualNativePhysicalStrongJetBudget432 v aE ν at'):
    ActualNativePhysicalStrongJetBudget432 (actualNativePhysicalCompressionProductReach432 (n:=n) (m:=m) u p b h v z ζ)
      (actualNativeCompressionProductEnvelope432 (n:=n) (m:=m) S P B H A z ζ sE pE bE hE aE) ν
      (actualNativeCompressionProductJetBudget432 st pt bt ht at' z ζ):=
  ActualNativePhysicalStrongJetBudget432.mul _ _ _ _ _ _ _
    (ActualNativePhysicalStrongJetBudget432.add _ _ _ _ _ _ _
      (actualNativePhysicalGramStrengthenedJet432 n m Read S P B H f g s a u p b h sE pE bE hE ν st pt bt ht z hs hp hb hh)
      (ActualNativePhysicalStrongJetBudget432.scale _ _ _ _ (ActualNativePhysicalStrongJetBudget432.one
        (actualNativePhysicalCompAnchor432 (n:=n) (m:=m) f g) s a ν) (-ζ))) ha
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalGramStrengthenedJet432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalCompressionProductStrengthenedJet432
