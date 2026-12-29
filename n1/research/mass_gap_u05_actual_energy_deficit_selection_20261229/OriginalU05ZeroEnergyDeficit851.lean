import XuGap.OriginalU05ZeroEnergySelection851
import Mathlib.Data.Complex.Exponential
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! Same original deficit H_i from Vacuum energy Lemma6(a):
 exponential integrability pays Fatou selection. Zeros of D_i can
 be removed in the single common conull exceptional set before any
 period subsequence is chosen. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace XuGap.NativeSchwartz
variable {A:Type} [MeasurableSpace A] (μ:Measure A)
 (H:ℕ→A→ℝ)

theorem originalU05Deficit_integrable851 (θ:ℝ) (hθ:0<θ) {C:ℝ≥0∞}
    (hm:∀ n,Measurable (H n))
    (hExp:∀ n,∫⁻ x,ENNReal.ofReal (Real.exp (θ*H n x)) ∂μ≤C):
    ∀ n,∫⁻ x,ENNReal.ofReal (H n x) ∂μ≤ENNReal.ofReal θ⁻¹*C:=by
  intro n
  have h (x:A):ENNReal.ofReal (H n x)≤
      ENNReal.ofReal θ⁻¹*ENNReal.ofReal (Real.exp (θ*H n x)):=by
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hθ.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_eq_div,le_div_iff₀ hθ,mul_comm (H n x)]
    linarith [Real.add_one_le_exp (θ*H n x)]
  have hmeas:Measurable (fun x=>ENNReal.ofReal (Real.exp (θ*H n x))):=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul (hm n)))
  exact (lintegral_mono h).trans (by rw [lintegral_const_mul _ hmeas];gcongr;exact hExp n)

theorem originalU05ZeroEnergy_oneCoupling851 (e:ℕ→A→ℝ)
    (he:∀ n,Integrable (e n) μ)
    (hL1:Tendsto (fun n=>∫ x,|e n x| ∂μ) atTop (𝓝 0))
    (θ:ℝ) (hθ:0<θ) {C:ℝ≥0∞} (hC:C≠∞)
    (hm:∀ n,Measurable (H n))
    (hExp:∀ n,∫⁻ x,ENNReal.ofReal (Real.exp (θ*H n x)) ∂μ≤C)
    (good:A→Prop) (hgood:∀ᵐ x ∂μ,good x) (hμ:μ≠0):
    ∃ ns:ℕ→ℕ,StrictMono ns∧∃ x:A,good x∧∃ b:ℕ,∃ k:ℕ→ℕ,StrictMono k∧
      (∀ n,ENNReal.ofReal (H (ns (k n)) x)<b) ∧ Tendsto (fun n=>e (ns (k n)) x) atTop (𝓝 0):=by
  let d:=fun n x=>ENNReal.ofReal (H n x)
  have hd:∀ n,Measurable (d n):=fun n=>ENNReal.measurable_ofReal.comp (hm n)
  have hfin:ENNReal.ofReal θ⁻¹*C≠∞:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC
  obtain ⟨ns,hns,ha⟩:=originalU05ZeroEnergy_boundedDeficit851 μ e d he hL1 hd hfin
    (originalU05Deficit_integrable851 μ H θ hθ hm hExp) good hgood
  haveI:NeBot (ae μ):=ae_neBot.2 hμ
  exact ⟨ns,hns,ha.exists⟩

theorem originalU05Energy_density_zero851 (e m a:ℕ→ℝ) (m0 a0:ℝ)
    (hm:Tendsto m atTop (𝓝 m0)) (ha:Tendsto a atTop (𝓝 a0))
    (ha0:0<a0) (he:Tendsto e atTop (𝓝 0))
    (hEq:∀ n,e n = -m n/a n):m0=0:=by
  have h: Tendsto e atTop (𝓝 (-m0/a0)):=((hm.neg.div ha ha0.ne').congr fun n=>(hEq n).symm)
  have hh:=tendsto_nhds_unique h he
  rcases div_eq_zero_iff.mp hh with h|h
  · exact neg_eq_zero.mp h
  · exact False.elim (ha0.ne' h)

#print axioms XuGap.NativeSchwartz.originalU05Deficit_integrable851
#print axioms XuGap.NativeSchwartz.originalU05ZeroEnergy_oneCoupling851
#print axioms XuGap.NativeSchwartz.originalU05Energy_density_zero851
end XuGap.NativeSchwartz
