import ActualOldNativeDetPhysicalCanonicalRareStage432
import ActualOldNativeDetBothTailCanonicalRadius432
/-! One literal fixed before-period determinant source radius for both
original own-window/covariance half and physical all-depth rare cover. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeInverseShell851 XuGap.ActualResolventExponential851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
theorem actualOldNativeDetRareCommonStageRadiusExists432(L:ℕ)(m ρ B α Cb:ℝ)
    (hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)(hα:0≤α)(hCb:0≤Cb):
    let M0:=B+2
    let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
    let KR:=splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
    let K:=M0⁻¹*KR
    let σ:=min (ρ/2) (γ/4)
    let Sh:=actualOldNativeRatioHalfShell432 L (σ/4)
    ∃r0:ℝ,200≤r0∧∀r:ℝ,r0≤r→∀b:ℕ,(b:ℝ)≤Cb*(1+r)→
    let ε:=Real.exp (-σ*(r/25))*(B*K)
    let KE:=Real.exp (-σ*(r/25))*B*KR
    let W0:=Real.sqrt (KR*KE/M0)*Sh
    let δW:=Real.sqrt (KE/M0)*Sh
    let C0:=Real.sqrt (B*(K*ε))
    let δC:=C0*Sh
    let J0:=(((2*b+1)^4*(12*L^4):ℕ):ℝ)*Sh
    K*ε≤1/(2*M0)∧δW*Real.exp α≤1/2∧δC*Real.exp α≤1/2∧
      4*J0*W0*Real.exp (3*α)+2*J0*C0*Real.exp (2*α)≤Real.exp (-σ*r/100) :=by
  intro M0 γ KR K σ Sh
  obtain ⟨r1,hr1,h1⟩:=actualOldNativeDetBothTailCanonicalRadius432 L m ρ B hm hm1 hρ hB
  obtain ⟨r2,hr2,h2⟩:=actualOldNativeDetPhysicalCanonicalRareStage432 L m ρ B α Cb hm hm1 hρ hB hα hCb
  refine ⟨max r1 r2,hr1.trans (le_max_left _ _),?_⟩
  intro r hr b hb
  exact ⟨(h1 r ((le_max_left _ _).trans hr)).1,h2 r ((le_max_right _ _).trans hr) b hb⟩
def actualOldNativeDetRareCommonStageRadius432(L:ℕ)(m ρ B α Cb:ℝ)
    (hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)(hα:0≤α)(hCb:0≤Cb):ℝ:=
  Classical.choose (actualOldNativeDetRareCommonStageRadiusExists432 L m ρ B α Cb hm hm1 hρ hB hα hCb)
theorem actualOldNativeDetRareCommonStageRadiusPrice432(L:ℕ)(m ρ B α Cb:ℝ)
    (hm:0<m)(hm1:m≤1)(hρ:0<ρ)(hB:0≤B)(hα:0≤α)(hCb:0≤Cb)
    (r:ℝ)(hr:actualOldNativeDetRareCommonStageRadius432 L m ρ B α Cb hm hm1 hρ hB hα hCb≤r)
    (b:ℕ)(hb:(b:ℝ)≤Cb*(1+r)):
    let M0:=B+2
    let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
    let KR:=splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
    let K:=M0⁻¹*KR
    let σ:=min (ρ/2) (γ/4)
    let Sh:=actualOldNativeRatioHalfShell432 L (σ/4)
    let ε:=Real.exp (-σ*(r/25))*(B*K)
    let KE:=Real.exp (-σ*(r/25))*B*KR
    let W0:=Real.sqrt (KR*KE/M0)*Sh
    let δW:=Real.sqrt (KE/M0)*Sh
    let C0:=Real.sqrt (B*(K*ε))
    let δC:=C0*Sh
    let J0:=(((2*b+1)^4*(12*L^4):ℕ):ℝ)*Sh
    200≤r∧K*ε≤1/(2*M0)∧δW*Real.exp α≤1/2∧δC*Real.exp α≤1/2∧
      4*J0*W0*Real.exp (3*α)+2*J0*C0*Real.exp (2*α)≤Real.exp (-σ*r/100) :=by
  intro M0 γ KR K σ Sh ε KE W0 δW C0 δC J0
  have h:=Classical.choose_spec (actualOldNativeDetRareCommonStageRadiusExists432 L m ρ B α Cb hm hm1 hρ hB hα hCb)
  exact ⟨h.1.trans hr,h.2 r hr b hb⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetRareCommonStageRadiusExists432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetRareCommonStageRadiusPrice432
