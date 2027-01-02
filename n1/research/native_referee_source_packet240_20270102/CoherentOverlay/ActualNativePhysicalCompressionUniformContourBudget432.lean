import ActualNativePhysicalCompressionProductStrengthenedJet432
import ActualOldOrdinaryGramContourInverse432
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
theorem actualNativeGramContourPointUpper432(lo hi t:ℝ)(hlo:0≤lo)(hhi:0≤hi):
    ‖actualOldOrdinaryGramContourPoint432 lo hi t‖≤lo/2+hi:=by
  let c:ℂ:=(((lo+hi)/2:ℝ):ℂ)
  let v:ℂ:=((hi/2:ℝ):ℂ)*Complex.exp (2*Real.pi*t*Complex.I)
  have hc:‖c‖=(lo+hi)/2:=by dsimp [c];rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hv:‖v‖=hi/2:=by
    dsimp [v]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),Complex.norm_exp]
    have he:((2*Real.pi*t*Complex.I:ℂ)).re=0:=by simp [Complex.mul_re,Complex.mul_im]
    rw [he,Real.exp_zero,mul_one]
  change ‖c+v‖≤_
  exact (norm_add_le _ _).trans (by rw [hc,hv];linarith)

variable {m0:ℕ}[NeZero m0]{I J Read:Type}
variable {A:ActualCountableColorPath I J Read}
    {f:I→NativeSite m0}{g:J→NativeSite m0}{s:Read→NativeSite m0}{a:ℝ}
theorem ActualNativePhysicalStrongJetBudget432.monoContour
    (u:ActualNativePhysicalPathReach432 A f g s a)(P:ActualNativeCommonPathJetEnvelope432 A)(ν:ℝ)(b c:ActualNativeJetTriple432)
    (hb:ActualNativePhysicalStrongJetBudget432 u P ν b)
    (h0:b.1≤c.1)(h1:b.2.1≤c.2.1)(h2:b.2.2≤c.2.2):
    ActualNativePhysicalStrongJetBudget432 u P ν c:=by
  have h:ActualNativePathJetBudgetTriple432 _ _ b:=hb
  exact ⟨actualNativePathBudgetMono432 _ _ _ h.value h0,actualNativePathBudgetMono432 _ _ _ h.first h1,actualNativePathBudgetMono432 _ _ _ h.second h2⟩

variable (n m:ℕ)[NeZero n][NeZero m](Reads:Type)
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
variable (S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Reads)
variable (P B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Reads)
variable (H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Reads)
variable (A':ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Reads)
variable (f':ActualOldNativeSpinSite432 n→NativeSite m)(g':ActualOldNativeSpinSite432 m→NativeSite m)
variable (s':Reads→NativeSite m)(a':ℝ)
def actualNativePhysicalCompressionUniformContourBudget432(st pt bt ht at':ActualNativeJetTriple432)(z:ℂ)(Z:ℝ):ActualNativeJetTriple432:=
  ((actualNativeColorGramJetBudget432 st pt bt ht z).add (ENNReal.ofReal Z,0,0)).mul at'
theorem actualNativePhysicalCompressionProductStrengthenedUniformJet432
    (u:ActualNativePhysicalPathReach432 S f' g' s' a')(p:ActualNativePhysicalPathReach432 P f' f' s' a')
    (b:ActualNativePhysicalPathReach432 B f' f' s' a')(h:ActualNativePhysicalPathReach432 H g' g' s' a')
    (v:ActualNativePhysicalPathReach432 A' (actualNativePhysicalCompAnchor432 (n:=n) (m:=m) f' g') (actualNativePhysicalCompAnchor432 (n:=n) (m:=m) f' g') s' a')
    (sE:ActualNativeCommonPathJetEnvelope432 S)(pE:ActualNativeCommonPathJetEnvelope432 P)
    (bE:ActualNativeCommonPathJetEnvelope432 B)(hE:ActualNativeCommonPathJetEnvelope432 H)(aE:ActualNativeCommonPathJetEnvelope432 A')
    (ν:ℝ)(st pt bt ht at':ActualNativeJetTriple432)(z ζ:ℂ)(Z:ℝ)(hZ:‖ζ‖≤Z)
    (hs:ActualNativePhysicalStrongJetBudget432 u sE ν st)(hp:ActualNativePhysicalStrongJetBudget432 p pE ν pt)
    (hb:ActualNativePhysicalStrongJetBudget432 b bE ν bt)(hh:ActualNativePhysicalStrongJetBudget432 h hE ν ht)
    (ha:ActualNativePhysicalStrongJetBudget432 v aE ν at'):
    ActualNativePhysicalStrongJetBudget432 (actualNativePhysicalCompressionProductReach432 (n:=n) (m:=m) u p b h v z ζ)
      (actualNativeCompressionProductEnvelope432 (n:=n) (m:=m) S P B H A' z ζ sE pE bE hE aE) ν
      (actualNativePhysicalCompressionUniformContourBudget432 st pt bt ht at' z Z):=by
  let hG:=actualNativePhysicalGramStrengthenedJet432 n m Reads S P B H f' g' s' a' u p b h sE pE bE hE ν st pt bt ht z hs hp hb hh
  let hI:=ActualNativePhysicalStrongJetBudget432.scale _ _ _ _
    (ActualNativePhysicalStrongJetBudget432.one (actualNativePhysicalCompAnchor432 (n:=n) (m:=m) f' g') s' a' ν) (-ζ)
  let hI':=ActualNativePhysicalStrongJetBudget432.monoContour _ _ _ _ (ENNReal.ofReal Z,0,0) hI
    (by simpa only [ActualNativeJetTriple432.one,ActualNativeJetTriple432.scale,norm_neg,mul_one] using ENNReal.ofReal_le_ofReal hZ)
    (by simp [ActualNativeJetTriple432.one,ActualNativeJetTriple432.scale])
    (by simp [ActualNativeJetTriple432.one,ActualNativeJetTriple432.scale])
  exact ActualNativePhysicalStrongJetBudget432.mul _ _ _ _ _ _ _
    (ActualNativePhysicalStrongJetBudget432.add _ _ _ _ _ _ _ hG hI') ha
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeGramContourPointUpper432
#print axioms Step17Source.Occupied.Marked.ActualNativePhysicalStrongJetBudget432.monoContour
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalCompressionProductStrengthenedUniformJet432
