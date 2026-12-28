import ConeRemainder

/-! # Continuous probe at zero from the unsmeared trace -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric

variable {F : ℕ → ℝ → ℂ} {x s : ℝ} {q : ℂ}

theorem cone_taylor_extension (p : ∀ i : ℕ, i ≤ 5 → ContinuousOn (F i) (Ioc 0 1))
    (d : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i : ℕ, i < 5 → HasDerivAt (F i) (F (i+1) s) s)
    (w : Integrable (cone_kernel F 0) cone_interval)
    (e : Tendsto (F 0) (𝓝[>] (0:ℝ)) (𝓝 q)) :
    ∃ f : ℝ → ℂ, f 0 = q ∧ ContinuousOn f (Icc 0 1) ∧
      (∀ s ∈ Ioc (0:ℝ) 1, f s = cone_taylor F 0 s) ∧
      ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt f (cone_kernel F 0 s) s := by
  let f := fun s : ℝ => cone_taylor F 0 1 + ∫ t in (1:ℝ)..s, cone_kernel F 0 t
  have eq (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : f s = cone_taylor F 0 s := by
    rw [cone_taylor_integral p d 0 hs]
    unfold f
    rw [intervalIntegral.integral_symm,sub_eq_add_neg]
  refine ⟨f,?_,?_,eq,?_⟩
  · unfold f
    rw [intervalIntegral.integral_symm,cone_taylor_trace p d w e,sub_eq_add_neg]
  · have r : IntervalIntegrable (cone_kernel F 0) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr w
    have h := intervalIntegral.continuousOn_primitive_interval' r
      (show (1:ℝ) ∈ uIcc 0 1 by simp)
    rw [uIcc_of_le zero_le_one] at h
    exact continuousOn_const.add h
  intro s hs
  refine (cone_taylor_deriv 0 (d s hs)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact eq t ⟨ht.1,ht.2.le⟩

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {J : ℕ → ℝ → G →L[ℂ] ℂ}

def cone_probe (J : ℕ → ℝ → G →L[ℂ] ℂ) (s : ℝ) : G →L[ℂ] ℂ :=
  J 0 s + (-(s:ℂ)) • J 1 s + ((-(s:ℂ))^2 / 2) • J 2 s +
    ((-(s:ℂ))^3 / 6) • J 3 s + ((-(s:ℂ))^4 / 24) • J 4 s

theorem cone_probe_zero (J : ℕ → ℝ → G →L[ℂ] ℂ) : cone_probe J 0 = J 0 0 := by
  ext v
  simp [cone_probe]

theorem cone_probe_continuous (p : ∀ i : ℕ, i ≤ 5 → ContinuousOn (J i) (Icc 0 1)) :
    ContinuousOn (cone_probe J) (Icc 0 1) := by
  have a := p 0 (by decide)
  have b := p 1 (by decide)
  have c := p 2 (by decide)
  have d := p 3 (by decide)
  have e := p 4 (by decide)
  unfold cone_probe
  fun_prop

theorem cone_probe_value (J : ℕ → ℝ → G →L[ℂ] ℂ) (a : ℝ → G) (s : ℝ) :
    cone_probe J s (a s) = cone_taylor (fun i t => J i t (a t)) 0 s := by
  simp only [cone_taylor,cone_probe,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,zero_sub,Complex.ofReal_neg]
  ring

#print axioms XuGap.EnergyUnits.cone_taylor_extension
#print axioms XuGap.EnergyUnits.cone_probe_zero
#print axioms XuGap.EnergyUnits.cone_probe_continuous
#print axioms XuGap.EnergyUnits.cone_probe_value

end EnergyUnits
end XuGap
