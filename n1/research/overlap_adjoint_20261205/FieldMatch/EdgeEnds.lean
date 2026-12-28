import EdgeDerivative

/-! # Entire propagation on each exterior energy band -/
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
open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z w : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

def edgeEndPhase (d : ℝ) (z : ℂ) (p : FourMomentum) :=
  Complex.exp (-z * ↑(firstMoment d p))

def edgeEnd (J : JointSpectrum H) (d : ℝ) (z : ℂ) := J.read (edgeEndPhase d z)

theorem edgeEndPhase_le (hd : 0 ≤ d) (hz : ‖z‖ ≤ r) (p : FourMomentum) :
    ‖edgeEndPhase d z p‖ ≤ Real.exp (r*d) := by
  simp only [edgeEndPhase, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Real.exp_le_exp]
  have h : -z.re ≤ ‖z‖ := by simpa using Complex.re_le_norm (-z)
  exact mul_le_mul (h.trans hz) (by simpa [max_eq_left hd] using firstMoment_le d p)
    (firstMoment_nonneg _ _) ((norm_nonneg _).trans hz)

theorem edgeEndPhase_bounded (hd : 0 ≤ d) (z : ℂ) : BoundedSymbol (edgeEndPhase d z) :=
  ⟨by unfold edgeEndPhase; have hm := firstMoment_measurable d; fun_prop,
    Real.exp (‖z‖*d),edgeEndPhase_le hd le_rfl⟩

omit [CompleteSpace H] in
theorem edgeEnd_bound (J : JointSpectrum H) (hd : 0 ≤ d) (hz : ‖z‖ ≤ r) :
    ‖edgeEnd J d z‖ ≤ Real.exp (r*d) :=
  J.cost (edgeEndPhase_bounded hd z) _ (edgeEndPhase_le hd hz)

omit [CompleteSpace H] in
theorem edgeEnd_remainder (J : JointSpectrum H) (hd : 0 ≤ d) (h : ‖w-z‖ * d ≤ 1) :
    ‖edgeEnd J d w - edgeEnd J d z - (w-z) • (-(edgeEnd J d z * J.HP d))‖ ≤
      Real.exp (‖z‖*d) * (‖w-z‖ * d)^2 := by
  have a := edgeEndPhase_bounded hd z
  have b := edgeEndPhase_bounded hd w
  have c := firstMoment_bounded d
  unfold edgeEnd JointSpectrum.HP
  rw [smul_neg,← neg_smul, neg_sub, ← J.sub b a, ← J.mul a c, ← J.scale _ (a.product c),
    ← J.sub (b.diff a) ((a.product c).scale _)]
  apply J.cost ((b.diff a).diff ((a.product c).scale _))
  intro p
  let t := firstMoment d p
  have ht : ‖(z-w) * (t:ℂ)‖ ≤ ‖w-z‖ * d := by
    rw [norm_mul, Complex.norm_of_nonneg (firstMoment_nonneg d p), norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (by simpa [max_eq_left hd] using firstMoment_le d p)
      (norm_nonneg _)
  have hk := Complex.exp_bound_sq (-z * (t:ℂ)) ((z-w) * (t:ℂ)) (ht.trans h)
  rw [show -z * (t:ℂ) + (z-w) * (t:ℂ) = -w * (t:ℂ) by ring,smul_eq_mul,
    mul_right_comm, mul_assoc] at hk
  exact hk.trans (mul_le_mul (edgeEndPhase_le hd le_rfl p)
    (pow_le_pow_left₀ (norm_nonneg _) ht _) (sq_nonneg _) (Real.exp_pos _).le)

omit [CompleteSpace H] in
theorem edgeEnd_deriv (J : JointSpectrum H) (hd : 0 ≤ d) (z : ℂ) :
    HasDerivAt (edgeEnd J d) (-(edgeEnd J d z * J.HP d)) z := by
  have h : HasDerivWithinAt (edgeEnd J d) (-(edgeEnd J d z * J.HP d)) univ z := by
    rw [hasDerivWithinAt_iff_tendsto, nhdsWithin_univ]
    have ht : Tendsto (fun w : ℂ => Real.exp (‖z‖*d) * ‖w-z‖ * d^2) (𝓝 z) (𝓝 0) := by
      have c : Continuous (fun w : ℂ => Real.exp (‖z‖*d) * ‖w-z‖ * d^2) := by fun_prop
      simpa using c.tendsto z
    refine squeeze_zero' (Eventually.of_forall (fun w => by positivity)) ?_ ht
    have he : Tendsto (fun w : ℂ => ‖w-z‖*d) (𝓝 z) (𝓝 0) := by
      simpa using (((tendsto_id (x := 𝓝 z)).sub_const z).norm.mul_const d)
    filter_upwards [he.eventually (ge_mem_nhds zero_lt_one)] with w hw
    by_cases heq : w = z
    · simp [heq]
    refine (mul_le_mul_of_nonneg_left (edgeEnd_remainder J hd hw)
      (by positivity : 0 ≤ ‖w-z‖⁻¹)).trans_eq ?_
    have h0 : ‖w-z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)
    field_simp
    ring
  exact h.hasDerivAt univ_mem

#print axioms XuGap.EnergyUnits.edgeEndPhase_le
#print axioms XuGap.EnergyUnits.edgeEndPhase_bounded
#print axioms XuGap.EnergyUnits.edgeEnd_bound
#print axioms XuGap.EnergyUnits.edgeEnd_remainder
#print axioms XuGap.EnergyUnits.edgeEnd_deriv

end EnergyUnits
end XuGap
