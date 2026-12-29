import XuGap.OriginalU05EnergyUniformFull851

/-! The original vacuum-energy selection starts from the actual
 family of normalized finite-period ratio equations and deficit
 estimates, deriving Eq23, selecting one coupling and periods.
 No separately assumed L1 convergence or original e=0. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace XuGap.NativeSchwartz
variable {A:Type} [MeasurableSpace A] (μ:Measure A) [IsFiniteMeasure μ]
 (e κ H:ℕ→ℕ→A→ℝ) (u:ℕ→ℕ→ℝ)
 (k:ℕ) (hk:0<k) {ρ C a b θ C0 C1:ℝ}
 (hρ:0≤ρ) (hρ':ρ<1)
 (hu:∀ i l,0≤u i l)
 (hBase:∀ i<k,∃ B:ℝ,∀ l,u i l≤B)
 (ha:0<a) (hb:0≤b)
 (hkappa:∀ i l,∀ᵐ x ∂μ,a≤κ i l x∧κ i l x≤b)
 (he:∀ i l,Integrable (e i l) μ)
 (hke:∀ i l,Integrable (fun x=>κ i l x*e i l x) μ)
 (hkn:∀ i l,Integrable (fun x=>κ i l x*max (-e i l x) 0) μ)
 (htrace:∀ i l,|∫ x,4*κ i l x*e i l x ∂μ|≤u i l)
 (hθ:0<θ) (hC0:0≤C0)
 (hExpInt:∀ i l,Integrable (fun x=>Real.exp (θ*H i l x)) μ)
 (hExp:∀ i l,∫ x,Real.exp (θ*H i l x) ∂μ≤C1)
 (hUpper:∀ i l,∀ᵐ x ∂μ,max (-e i l x) 0≤C0*Real.exp ((θ/2)*H i l x))
 (hLow:∀ K ε:ℝ,0<ε→∀ᶠ i in (atTop:Filter ℕ),∀ l,∀ᵐ x ∂μ,H i l x≤K→max (-e i l x) 0≤ε)
 (hRec:∀ i l,u (i+k) l≤ρ*(u i (l+1)+C*originalU05EnergyNegSup851 μ e i))
 (hMeas:∀ i l,Measurable (H i l))

include hk hρ hρ' hu hBase ha hb hkappa he hke hkn htrace hθ hC0 hExpInt hExp hUpper hLow hRec hMeas in
theorem originalU05EnergyActualSelection851 (good:A→Prop)
    (hgood:∀ᵐ x ∂μ,good x) (hμ:μ≠0):
    ∃ ns:ℕ→ℕ,StrictMono ns∧∃ x:A,good x∧∃ b:ℕ,∃ k:ℕ→ℕ,StrictMono k∧
      (∀ n,ENNReal.ofReal (H (ns (k n)) 0 x)<b) ∧ Tendsto (fun n=>e (ns (k n)) 0 x) atTop (𝓝 0):=by
  have hL1:Tendsto (fun i=>∫ x,|e i 0 x| ∂μ) atTop (𝓝 0):=by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [originalU05EnergyUniformFull851 μ e κ H u k hk hρ hρ' hu hBase
      ha hb hkappa he hke hkn htrace hθ hC0 hExpInt hExp hUpper hLow hRec ε hε] with i hi
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _=>abs_nonneg _)]
    exact hi 0
  have hExp0 (i:ℕ):∫⁻ x,ENNReal.ofReal (Real.exp (θ*H i 0 x)) ∂μ≤ENNReal.ofReal C1:=by
    rw [←ofReal_integral_eq_lintegral_ofReal (hExpInt i 0) (Eventually.of_forall fun _=>Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hExp i 0)
  exact originalU05ZeroEnergy_oneCoupling851 μ (fun i=>H i 0) (fun i=>e i 0)
    (fun n=>he n 0) hL1 θ hθ ENNReal.ofReal_ne_top (fun n=>hMeas n 0) hExp0 good hgood hμ

#print axioms XuGap.NativeSchwartz.originalU05EnergyActualSelection851
end XuGap.NativeSchwartz
