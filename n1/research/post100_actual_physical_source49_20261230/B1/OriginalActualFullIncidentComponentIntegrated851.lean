import OriginalFullIncidentSelectedOwnerPayloadEnergy851
import OriginalActualSelectedComponentL1Integrable_851

/-! Original complete selected finite payload with actual full-incident
owner queries, genuine frozen-owner factors, selected optional ratio
labels, and actual distinct vector-tail event. The signed (12.9)
integral and complex Integrable follow from the literal product;
there is no independent henv or final signed L1 assumption. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators ENNReal Matrix
open Matrix MeasureTheory Finset Set XuGap
variable {X Seed Label L γ ι κ χ : Type} [PseudoMetricSpace X] [Fintype X]
  [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L]
  [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
local instance (sites:Seed→Finset X)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _

theorem originalActualFullIncidentComponentIntegrated851
    (sites : Seed→Finset X) (r : ℝ) (hr : 0≤r) (kind : Label→OriginalShortMandatoryKind851)
    (anchors : Label→Finset X)
    (hdiam : ∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (mandatory : Label→(ι→ℝ)→ℂ)
    (frozen : Finset L) (site : L→X) (frozenFactor : L→(ι→ℝ)→ℂ)
    (hfrozen : ∀ l∈frozen, ∃ s, site l∈originalFullSeedHalo851 sites r s)
    (ratio : γ→(ι→ℝ)→ℂ) (base score : (ι→ℝ)→ℂ)
    (ownerPrice : originalFullSeedComponent851 sites r→ℝ)
    (F : γ→(ι→ℝ)→ℝ) (P : (ι→ℝ)→ℝ) (B₀ : ℝ)
    (howner0 : ∀ c,0≤ownerPrice c) (hF0 : ∀ g z,0≤F g z)
    (hB₀ : 0≤B₀)
    (howner : ∀ c z, ‖(∏ l ∈ originalFullMandatoryQueries851 sites r kind anchors c, mandatory l z) *
      (∏ l ∈ originalFullFrozenFor851 sites r frozen site c, frozenFactor l z)‖≤ownerPrice c)
    (hratio : ∀ g z,‖ratio g z‖≤F g z) (hbase : ∀ z,‖base z‖≤B₀)
    (hscore : ∀ z,‖score z‖≤P z)
    (e : κ×χ↪ι) (R : ℝ)
    (hrare : ∀ z, ¬ (∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2) → base z=0)
    (Q C : Matrix ι ι ℝ) (hQ : Q.PosDef) (β : ℂ) (hβ : 0<β.re)
    {K D a S : ℝ} (hK : 0<K) (hC : (β.re • Q)*C=1)
    (hcap : (K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (ha : 0≤a) (has : 2*a≤1/(2*K))
    (d : γ→ι→ℝ) (x : γ→ℝ)
    (hd : ∀ g i,0≤d g i) (hx : ∀ g,0≤x g)
    (hD : ∀ g,∑ i,d g i≤D)
    (hsmall : ∀ i,16*(∑ g,d g i*x g)≤1/(2*K))
    (hmF : ∀ g,Measurable (F g))
    (hFbound : ∀ g z,F g z≤x g*Real.exp (2*x g*(1+∑ i,d g i*(z i)^2)))
    (k : ℕ) (hS : 0≤S) (hmP : Measurable P)
    (hP : ∀ z,0≤P z ∧ P z≤S*(1+∑ i,(z i)^2)^k)
    (hf : Measurable (originalFullSelectedActualPayload851 sites r kind anchors mandatory frozen frozenFactor ratio base score)) :
    let f:=originalFullSelectedActualPayload851 sites r kind anchors mandatory frozen frozenFactor ratio base score
    let B:=(∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),ownerPrice c)*B₀
    let price:=ENNReal.ofReal B*
        (ENNReal.ofReal ((∏ g,x g)^4*Real.exp ((8+16*K*D)*(∑ g,x g))))^(1/4:ℝ)*
        (ENNReal.ofReal (Real.exp ((2*a*K*(Fintype.card χ:ℝ)-a*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
        (ENNReal.ofReal (S^2*((2*k).factorial:ℝ)*
          (4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)
    (∫⁻ z, ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖) ≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price ∧
    Integrable (fun z=>MagneticGrid.originalJoinedDensity944 Q β z * f z) := by
  classical
  intro f B price
  have hB : 0≤B := mul_nonneg (Finset.prod_nonneg fun c _=>howner0 c) hB₀
  have he := originalFullSelectedActualPayloadEnvelope851 sites r hr kind anchors hdiam mandatory
    frozen site frozenFactor hfrozen ratio base score ownerPrice F P B₀ howner0 hF0
    (fun z=>(hP z).1) hB₀ howner hratio hbase hscore e R hrare
  have henv : ∀ z, ENNReal.ofReal ‖f z‖≤
      ENNReal.ofReal (B*(∏ g,F g z)*P z)*
      ({z:ι→ℝ|∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}.indicator (fun _=>1) z) := he
  have hReal : (∫⁻ z, ENNReal.ofReal ‖f z‖ ∂originalGaussianMeasure944 (β.re • Q)) ≤ price := by
    apply (lintegral_mono henv).trans
    exact originalSelectedGaussianComponent944 C (β.re • Q) hK
      (originalPositiveCovarianceScale944 hQ hβ) hC hcap ha has e d x F hd hx hD hsmall hF0 hmF
      hFbound k P (fun _=>B) hS hmP hP hB (fun _=>⟨hB,le_rfl⟩)
  have hfinite : price ≠ ⊤ := by
    unfold price
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ?_) ?_
    all_goals exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  constructor
  · rw [originalSelectedSignedL1_851 Q hQ β hβ f hf]
    exact mul_le_mul_left' hReal _
  · exact originalSelectedSignedIntegrable851 Q hQ β hβ f hf price hfinite hReal

#print axioms originalActualFullIncidentComponentIntegrated851
end XuGap.NativeSchwartz
end
