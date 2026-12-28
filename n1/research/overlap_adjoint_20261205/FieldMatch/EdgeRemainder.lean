import EdgeColumns

/-! # Quadratic remainder on the entire closed right half-plane -/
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

def edgePhase (z : ℂ) (p : FourMomentum) := Complex.exp (-z * ↑(max p.1 0))

theorem edgePhase_norm (z : ℂ) (p : FourMomentum) :
    ‖edgePhase z p‖ = Real.exp (-z.re * max p.1 0) := by
  simp [edgePhase, Complex.norm_exp]

theorem edgePhase_le (hz : 0 ≤ z.re) (p : FourMomentum) : ‖edgePhase z p‖ ≤ 1 := by
  rw [edgePhase_norm,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (le_max_right _ _)

theorem edgePhase_bounded (hz : 0 ≤ z.re) : BoundedSymbol (edgePhase z) :=
  ⟨by unfold edgePhase; fun_prop, 1, edgePhase_le hz⟩

theorem edgePhase_remainder (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) (p : FourMomentum) :
    ‖edgePhase w p - edgePhase z p - (z-w) * (edgePhase z p * ↑(max p.1 0))‖ ≤
      3 * ‖w-z‖^2 * (max p.1 0)^2 := by
  let a := max p.1 0
  have ha : 0 ≤ a := le_max_right _ _
  have ht : ‖(z-w) * (a:ℂ)‖ = ‖w-z‖ * a := by
    rw [norm_mul,Complex.norm_of_nonneg ha,norm_sub_rev]
  have heq : (z-w) * (edgePhase z p * ↑(max p.1 0)) =
      (z-w) * (a:ℂ) * edgePhase z p := by change _ * (_ * (a:ℂ)) = _; ring
  rw [heq]
  rcases le_or_gt (‖w-z‖ * a) 1 with h|h
  · have hk := Complex.exp_bound_sq (-z * (a:ℂ)) ((z-w) * (a:ℂ)) (ht.trans_le h)
    rw [show -z * (a:ℂ) + (z-w) * (a:ℂ) = -w * (a:ℂ) by ring,
      smul_eq_mul, ht] at hk
    refine hk.trans ?_
    change ‖edgePhase z p‖ * (‖w-z‖ * a)^2 ≤ 3 * ‖w-z‖^2 * a^2
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((edgePhase_le hz p).trans (by norm_num)) (by positivity))
      (by positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,ht]
  have hl := (norm_sub_le (edgePhase w p) (edgePhase z p)).trans
    (add_le_add (edgePhase_le hw p) (edgePhase_le hz p))
  refine (add_le_add hl (mul_le_mul_of_nonneg_left (edgePhase_le hz p) (by positivity :
    0 ≤ ‖w-z‖ * a))).trans ?_
  change _ ≤ 3 * ‖w-z‖^2 * a^2
  rw [mul_one, mul_assoc, ← mul_pow]
  nlinarith

omit [CompleteSpace H] in
theorem edge_symbol_dom (J : JointSpectrum H) {f g : FourMomentum → ℂ}
    (hf : BoundedSymbol f) (hg : BoundedSymbol g) (hc : 0 ≤ C)
    (h : ∀ p, ‖f p‖ ≤ C * ‖g p‖) (u : H) :
    ‖J.read f u‖ ≤ C * ‖J.read g u‖ := by
  haveI := J.finite u
  have hi {a : FourMomentum → ℂ} (ha : BoundedSymbol a) :
      Integrable (fun p => ‖a p‖^2) (J.μ u) := by
    obtain ⟨A,hA⟩ := ha.2
    refine (integrable_const (A^2)).mono' (ha.1.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hA p) _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,J.square hf,J.square hg,← integral_const_mul]
  refine integral_mono (hi hf) ((hi hg).const_mul _) fun p => ?_
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h p) 2

#print axioms XuGap.EnergyUnits.edgePhase_norm
#print axioms XuGap.EnergyUnits.edgePhase_le
#print axioms XuGap.EnergyUnits.edgePhase_bounded
#print axioms XuGap.EnergyUnits.edgePhase_remainder
#print axioms XuGap.EnergyUnits.edge_symbol_dom

end EnergyUnits
end XuGap
