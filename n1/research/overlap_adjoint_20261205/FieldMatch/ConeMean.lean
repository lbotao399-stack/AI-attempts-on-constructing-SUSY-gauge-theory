import ConeSequence

/-! # A weighted fundamental theorem at the vertex -/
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

variable {f g : ℝ → ℂ} {h : ℝ}

def cone_test (h : ℝ) (f g : ℝ → ℂ) (s : ℝ) : ℂ :=
  (s:ℂ)^4 * (5 * f s + ((s:ℂ)^5 - (h:ℂ)^5) * g s)

def cone_mean (h : ℝ) (f g : ℝ → ℂ) : ℂ :=
  ((h:ℂ)^5)⁻¹ * ∫ s in (0:ℝ)..h, cone_test h f g s

theorem cone_test_integrable (p : IntervalIntegrable f volume 0 h)
    (q : IntervalIntegrable (fun s => (s:ℂ)^4 * g s) volume 0 h) :
    IntervalIntegrable (cone_test h f g) volume 0 h := by
  have e : cone_test h f g = fun s : ℝ =>
      (s:ℂ)^4 * 5 * f s + ((s:ℂ)^5 - (h:ℂ)^5) * ((s:ℂ)^4 * g s) := by
    funext s
    unfold cone_test
    ring
  rw [e]
  exact (p.continuousOn_mul (show ContinuousOn (fun s : ℝ => (s:ℂ)^4 * 5) _ by
    fun_prop)).add (q.continuousOn_mul
      (show ContinuousOn (fun s : ℝ => (s:ℂ)^5 - (h:ℂ)^5) _ by fun_prop))

theorem cone_identity (a : 0 < h) (p : ContinuousOn f (Icc 0 h))
    (q : IntervalIntegrable (fun s => (s:ℂ)^4 * g s) volume 0 h)
    (d : ∀ s ∈ Ioo 0 h, HasDerivAt f ((s:ℂ)^4 * g s) s) :
    cone_mean h f g = f 0 := by
  let k := fun s : ℝ => ((s:ℂ)^5 - (h:ℂ)^5) * f s
  have kc : ContinuousOn k (Icc 0 h) :=
    (show ContinuousOn (fun s : ℝ => (s:ℂ)^5 - (h:ℂ)^5) _ by fun_prop).mul p
  have kd : ∀ s ∈ Ioo 0 h, HasDerivAt k (cone_test h f g s) s := by
    intro s hs
    have r : HasDerivAt (fun x : ℝ => (x:ℂ)^5) (5*(s:ℂ)^4) s := by
      simpa using (hasDerivAt_pow 5 s).ofReal_comp
    have m := (r.sub_const ((h:ℂ)^5)).mul (d s hs)
    convert m using 1
    unfold cone_test
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le a.le kc kd
    (cone_test_integrable (p.intervalIntegrable_of_Icc a.le) q)
  unfold cone_mean
  rw [eq]
  simp only [k,sub_self,Complex.ofReal_zero,zero_pow (by decide : 5 ≠ 0),zero_mul,zero_sub,
    neg_mul,neg_neg]
  exact inv_mul_cancel_left₀ (pow_ne_zero _ (by exact_mod_cast a.ne' : (h:ℂ) ≠ 0)) _

theorem cone_constant (x : ℂ) (a : 0 < h) :
    cone_mean h (fun _ => x) (fun _ => 0) = x := by
  apply cone_identity a continuousOn_const
  · simp
  intro s _
  simpa using (hasDerivAt_const s x)

#print axioms XuGap.EnergyUnits.cone_test_integrable
#print axioms XuGap.EnergyUnits.cone_identity
#print axioms XuGap.EnergyUnits.cone_constant

end EnergyUnits
end XuGap
