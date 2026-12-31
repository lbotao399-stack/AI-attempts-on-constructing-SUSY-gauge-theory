import ChargeLimit.HeatSpectrum
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Identify the interior kernel on one real translate of the
distinguished imaginary ray. Fourier inversion and the spectral
multiplier identity allow evaluation against every Schwartz test. -/
noncomputable section
open Paper Complex Filter MeasureTheory Set FourierTransform
open scoped Topology SchwartzMap FourierTransform InnerProductSpace
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {H : ComplexPoints k → ℂ} {N : ℕ} {C : ℝ} {z : ComplexPoints k}
  {F : Functional k} {φ : 𝓢(Bundle k,ℂ)}

variable {g : Bundle k → ℂ} {B c : ℝ}

lemma Boundary.edge_test (hf : Boundary H F) (h : Bound H N C)
    (hg : Function.HasTemperateGrowth g) (h1 : ∀ ξ ∈ jointCone k, ∀ᶠ x in 𝓝 ξ, g x = 1)
    (hd : Damped g (edgeLine k) B c) (hc : 0 < c) (φ : 𝓢(Bundle k,ℂ)) :
    F (edgeTest g (edgeLine k) φ 1) = slice H (vertical k 1) φ := by
  let M := SchwartzMap.smulLeftCLM ℂ (edgeFactor g (edgeLine k) 1)
  refine compact_induction (P:=fun ψ => F (M ψ) = slice H (vertical k 1) ψ)
    (isClosed_eq (F.continuous.comp M.continuous)
      (h.frequency (vertical_tube k one_pos)).continuous) ?_ φ
  intro ψ hψ
  have he : F (M ψ) = F (phase hψ (vertical k 1)) := by
    refine (hf.restricted h).congr fun ξ hξ => ?_
    filter_upwards [h1 ξ hξ] with x hx
    change edgeTest g (edgeLine k) ψ 1 x = _
    rw [edge_apply hg hd hc.le zero_le_one,phase_apply,edgeFactor,hx,one_mul,one_smul,mul_comm]
    rfl
  rw [he,hf _ (phase_compact hψ _),initial,phase_add,add_neg_cancel,phase_zero]

lemma Boundary.integral (hf : Boundary H F) (h : Bound H N C) (P : 𝓢(Bundle k,ℂ)) :
    (∫ x : Bundle k, P x * continuation F (vertical k 1 + realAxis x)) =
      smear H (vertical k 1) P := by
  let z := vertical k 1
  obtain ⟨δ,hδ,hm⟩ := cone_margin (vertical_tube k one_pos)
  let g := cutoff (imaginary z) δ
  have hg : Function.HasTemperateGrowth g := cutoff_growth (imaginary z) δ
  have h1 := hm.near_one hδ
  have hd : Damped g (edgeLine k) (2 * Real.pi * (2+δ)) (Real.pi*δ) :=
    zone_damped hδ (center_mem z hδ)
  have hc := mul_pos Real.pi_pos hδ
  have he := ((hf.restricted h).edge_integral hg h1 hd hc one_pos P).2
  simp_rw [shift_eq] at he
  rw [he,hf.edge_test h hg h1 hd hc,slice,fourier_fourierInv_eq]

theorem Boundary.on_slice (hf : Boundary H F) (h : Bound H N C) (x : Bundle k) :
    continuation F (vertical k 1 + realAxis x) = H (vertical k 1 + realAxis x) := by
  let z := vertical k 1
  have hz := vertical_tube k one_pos
  let G (x : Bundle k) := continuation F (z + realAxis x) - H (z + realAxis x)
  have hr := hf.restricted h
  have hc : Continuous G := (hr.holomorphic.continuousOn.sub h.analytic.continuousOn).comp_continuous
    (continuous_const.add (real_continuous k)) (add_real hz)
  have he : G =ᵐ[volume] (fun _ => 0) := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable
    intro f hd hs
    let P : 𝓢(Bundle k,ℂ) := (hs.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hd)
    have hi := (hr.edge P).1 1 one_pos
    simp_rw [shift_eq] at hi
    simp_rw [Complex.real_smul]
    change (∫ y, P y * (continuation F (z + realAxis y) - H (z + realAxis y))) = 0
    simp_rw [mul_sub]
    rw [integral_sub hi (h.integrable hz P)]
    exact sub_eq_zero.mpr (hf.integral h P)
  exact sub_eq_zero.mp (congrFun (MeasureTheory.Measure.eq_of_ae_eq he hc continuous_const) x)

end ChargeLimit.Heat
