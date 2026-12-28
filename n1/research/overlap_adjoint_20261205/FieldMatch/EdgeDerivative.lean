import EdgeRemainder

/-! # One-sided operator norm derivative of an actual smooth column -/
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

def edgeWave (J : JointSpectrum H) (z : ℂ) := J.read (edgePhase z)

omit [CompleteSpace H] in
theorem edgeWave_bound (J : JointSpectrum H) (hz : 0 ≤ z.re) : ‖edgeWave J z‖ ≤ 1 :=
  J.cost (edgePhase_bounded hz) _ (edgePhase_le hz)

omit [CompleteSpace H] in
theorem edge_cut_remainder (J : JointSpectrum H) (hz : 0 ≤ z.re) (hw : 0 ≤ w.re)
    (e : ℝ) (u : H) :
    ‖((edgeWave J w - edgeWave J z) * J.cut e - (z-w) • (edgeWave J z * J.HP e)) u‖ ≤
      3 * ‖w-z‖^2 * ‖(J.HP e * J.HP e) u‖ := by
  have a := edgePhase_bounded hz
  have b := edgePhase_bounded hw
  have c := firstMoment_bounded e
  have k := energySymbol_bounded e
  unfold edgeWave JointSpectrum.HP JointSpectrum.cut
  rw [← J.sub b a, ← J.mul (b.diff a) k, ← J.mul a c, ← J.scale _ (a.product c),
    ← J.sub ((b.diff a).product k) ((a.product c).scale _), ← J.mul c c]
  refine edge_symbol_dom _ (((b.diff a).product k).diff ((a.product c).scale _))
    (c.product c) (by positivity) (fun p => ?_) u
  by_cases hp : p.1 ≤ e
  · simpa only [energySymbol, firstMoment, if_pos hp, mul_one, norm_mul,
      Complex.norm_of_nonneg (le_max_right p.1 0), sq (max p.1 0)] using edgePhase_remainder hz hw p
  simp [energySymbol, firstMoment, hp]

omit [CompleteSpace H] in
theorem edge_remainder (J : JointSpectrum H) (hz : 0 ≤ z.re) (hw : 0 ≤ w.re)
    (A B D : Oph) (h : ∀ e, 0 ≤ e → J.cut e * B = J.HP e * A ∧
      J.cut e * D = J.HP e * J.HP e * A) :
    ‖edgeWave J w * A - edgeWave J z * A - (w-z) • (-(edgeWave J z * B))‖ ≤
      3 * ‖w-z‖^2 * ‖D‖ := by
  rw [smul_neg,← neg_smul,neg_sub,← sub_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,mul_assoc (3 * ‖w-z‖^2)]
  let L := edgeWave J w - edgeWave J z
  have ht := (L.continuous.tendsto _).comp (J.cut_tendsto (A u))
  have hs := ((edgeWave J z).continuous.tendsto _).comp (J.cut_tendsto (B u))
  have hl := (ht.sub (hs.const_smul (z-w))).norm
  refine (le_of_tendsto_of_tendsto hl ((J.cut_tendsto (D u)).norm.const_mul (3 * ‖w-z‖^2))
    ?_).trans (mul_le_mul_of_nonneg_left (D.le_opNorm _) (by positivity))
  filter_upwards with n
  have hn := h n (Nat.cast_nonneg _)
  have t := edge_cut_remainder J hz hw n (A u)
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply (J.HP n) A,
    ← hn.1,← ContinuousLinearMap.mul_apply (J.HP n * J.HP n) A, ← hn.2] at t
  exact t

omit [CompleteSpace H] in
theorem edgeWave_deriv (J : JointSpectrum H) (hz : 0 ≤ z.re)
    (A B D : Oph) (h : ∀ e, 0 ≤ e → J.cut e * B = J.HP e * A ∧
      J.cut e * D = J.HP e * J.HP e * A) :
    HasDerivWithinAt (fun w => edgeWave J w * A) (-(edgeWave J z * B))
      {w | 0 ≤ w.re} z := by
  refine hasDerivWithinAt_iff_tendsto.mpr ?_
  have ht : Tendsto (fun w : ℂ => 3 * ‖w-z‖ * ‖D‖) (𝓝[{w : ℂ | 0 ≤ w.re}] z) (𝓝 0) := by
    have c : Continuous (fun w : ℂ => 3 * ‖w-z‖ * ‖D‖) := by fun_prop
    simpa using (c.tendsto z).mono_left
      (nhdsWithin_le_nhds (s := {w : ℂ | 0 ≤ w.re}))
  refine squeeze_zero' (Eventually.of_forall (fun w => by positivity)) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with w hw
  by_cases he : w = z
  · simp [he]
  refine (mul_le_mul_of_nonneg_left (edge_remainder J hz hw A B D h)
    (by positivity : 0 ≤ ‖w-z‖⁻¹)).trans_eq ?_
  have h0 : ‖w-z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
  field_simp
  ring

#print axioms XuGap.EnergyUnits.edgeWave_bound
#print axioms XuGap.EnergyUnits.edge_cut_remainder
#print axioms XuGap.EnergyUnits.edge_remainder
#print axioms XuGap.EnergyUnits.edgeWave_deriv

end EnergyUnits
end XuGap
