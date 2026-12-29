import XuGap.ActualCommonRNSpectralPhysicalApprox
import XuGap.OriginalU06HeatCut851
import XuGap.ActualEnergyWindow
noncomputable section
open Set MeasureTheory Filter Topology
open scoped CompactlySupported
namespace XuGap.NativeSchwartz
theorem originalHeatCompactApprox851 {t:ℝ} (ht:0≤t):
    ActualCompactApprox (originalWordHeatSymbol851 t):=
  actualCompactApprox_cont _ (by unfold originalWordHeatSymbol851;fun_prop) 1 (originalWordHeatUnit851 ht)

theorem originalInverseCompactApprox851 {t e:ℝ} (ht:0≤t) (he:0≤e):
    ActualCompactApprox (originalU06InverseSymbol851 t e):=by
  let f:FourMomentum→ℂ:=fun p=>Real.exp (t*min (max p.1 0) e)
  have hc:Continuous f:=by unfold f;fun_prop
  have hb (p:FourMomentum):‖f p‖≤Real.exp (t*e):=by
    unfold f
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)
  apply ((actualCompactApprox_cut e).mul (actualCompactApprox_cont f hc _ hb)).congrFuture
  intro p _
  by_cases hp:p.1≤e
  · simp only [energySymbol,originalU06InverseSymbol851,hp,if_true,one_mul,f]
    rw [min_eq_left (max_le hp he)]
  · simp [originalU06InverseSymbol851,energySymbol,hp]

theorem actualWindowCompactApprox851 (e:ℝ) (he:0≤e) (j:ℕ):
    ActualCompactApprox (actualEnergyWindowSymbol e j):=by
  by_cases hj:j=0
  · subst j
    exact (actualCompactApprox_cut (e*(0+2))).congrFuture (fun p _=>by simp [actualEnergyWindowSymbol,energySymbol])
  · apply ((actualCompactApprox_cut (e*((j:ℝ)+2))).sub (actualCompactApprox_cut (e*j))).congrFuture
    intro p _
    have hE:e*(j:ℝ)≤e*((j:ℝ)+2):=mul_le_mul_of_nonneg_left (by linarith) he
    by_cases hp:p.1≤e*(j:ℝ)
    · simp [actualEnergyWindowSymbol,energySymbol,hp,hp.trans hE,hj,not_lt.mpr hp]
    · by_cases hq:p.1≤e*((j:ℝ)+2)
      · simp [actualEnergyWindowSymbol,energySymbol,hp,hq,hj,lt_of_not_ge hp]
      · simp [actualEnergyWindowSymbol,energySymbol,hp,hq,hj]

theorem actualWindowWaveCompactApprox851 (e:ℝ) (he:0≤e) (j:ℕ) (x:Momentum):
    ActualCompactApprox (fun p=>translationWave (splitPosition (e⁻¹•x)) p*actualEnergyWindowSymbol e j p):=
  (actualCompactApprox_wave _).mul (actualWindowCompactApprox851 e he j)
#print axioms originalHeatCompactApprox851
#print axioms originalInverseCompactApprox851
#print axioms actualWindowCompactApprox851
#print axioms actualWindowWaveCompactApprox851
end XuGap.NativeSchwartz
