import OriginalActualFullIncidentNativeCombined432
import ActualOldLaterNextOutputBasisIntegratedEnvelope432

/-! Direct real integral scalar hR from the actual original
full incident Eq12.9 source, not a new conditional probability.
Use the literal selected mandatory/frozen/ratio/base/score
payload, with the original rare event and actual normalized
complex density. This is the scalar factor consumed once by
the common NEXT output basis source; original geometric/owner
price, integrability and guard inputs remain actual premises. -/
namespace XuGap.NativeSchwartz
open scoped BigOperators ENNReal Matrix
open Matrix MeasureTheory Finset Set XuGap
open Step17Source.Occupied.HardTwo
noncomputable section
variable {X Seed Label L γ ι κ χ : Type} [PseudoMetricSpace X] [Fintype X]
  [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L]
  [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
local instance (sites:Seed→Finset X)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
theorem actualOldOriginalFullIncidentScalarRealPrice432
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
    let R0:ℝ:=(ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price).toReal
    Integrable (fun z=>‖f z‖*‖actualComplexDensity Q β z‖) ∧
      (∫ z,‖f z‖*‖actualComplexDensity Q β z‖)≤R0 := by
  classical
  intro f B price R0
  obtain ⟨hL,hI⟩:=originalActualFullIncidentComponentIntegrated851 sites r hr kind anchors hdiam
    mandatory frozen site frozenFactor hfrozen ratio base score ownerPrice F P B₀
    howner0 hF0 hB₀ howner hratio hbase hscore e R hrare Q C hQ β hβ hK hC hcap
    ha has d x hd hx hD hsmall hmF hFbound k hS hmP hP hf
  change (∫⁻ z,ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z*f z‖)≤
    ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price at hL
  change Integrable (fun z=>MagneticGrid.originalJoinedDensity944 Q β z*f z) at hI
  have hnorm:∀z:ι→ℝ,‖MagneticGrid.originalJoinedDensity944 Q β z*f z‖=
      ‖f z‖*‖actualComplexDensity Q β z‖:=by
    intro z
    rw [norm_mul,mul_comm]
    rfl
  have hInt:Integrable (fun z=>‖f z‖*‖actualComplexDensity Q β z‖):=by
    have hn:=hI.norm
    simp_rw [hnorm] at hn
    exact hn
  have hfin:ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price≠⊤:=by
    unfold price
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ?_) ?_
    all_goals exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  refine ⟨hInt,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun z=>mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      hInt.aestronglyMeasurable]
  simp_rw [hnorm] at hL
  exact ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin hL) hfin hL

end
end XuGap.NativeSchwartz
