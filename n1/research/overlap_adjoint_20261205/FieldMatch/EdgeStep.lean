import EdgeStage

/-! # A uniform power weight for consecutive energy cutoffs -/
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

variable (hc : ∀ e, 0 ≤ e → J.cut e = s.P e) (hd : 0 < d)

omit [CompleteSpace H] in
theorem edgeTail_le (J : JointSpectrum H) (hz : 0 ≤ z.re) (e : ℝ) :
    ‖edgeWave J z - J.cut e * edgeWave J z * J.cut e‖ ≤ Real.exp (-z.re * e) := by
  have a := energySymbol_bounded e
  have b := edgePhase_bounded hz
  unfold edgeWave JointSpectrum.cut
  rw [← J.mul a b,← J.mul (a.product b) a,← J.sub b ((a.product b).product a)]
  apply J.cost (b.diff ((a.product b).product a))
  intro p
  by_cases h : p.1 ≤ e
  · simp [energySymbol,h,(Real.exp_pos _).le]
  simp only [energySymbol,if_neg h,zero_mul,sub_zero,edgePhase_norm]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    ((le_of_not_ge h).trans (le_max_left _ _)) (neg_nonpos.mpr hz))

omit [CompleteSpace H] in
theorem edge_aux_mul {A B : Oph} {u v : ℝ} (ha : ‖A‖ ≤ u) (hb : ‖B‖ ≤ v) :
    ‖A*B‖ ≤ u*v :=
  (norm_mul_le A B).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

include hc hd in
theorem edgeStage_step (X Y : Ops J.resolution.smooth) (hz : 0 ≤ z.re)
    {f : ℝ} (h : d ≤ e) (k : e ≤ f) :
    ‖edgeStage J d (cutAt s f X) (cutAt s f Y) z -
      edgeStage J d (cutAt s e X) (cutAt s e Y) z‖ ≤
    ‖cutAt s f X‖ * ‖cutAt s f Y‖ * Real.exp (-z.re * e) := by
  have he := hd.trans_le h
  have eq (A B : Oph) : edgeStage J d A B z -
      edgeStage J d (J.cut e * A * J.cut e) (J.cut e * B * J.cut e) z =
      J.cut d * A * (edgeWave J z - J.cut e * edgeWave J z * J.cut e) * B * J.cut d := by
    unfold edgeStage
    rw [mul_sub, sub_mul, sub_mul]
    simp only [← mul_assoc,J.nested h]
    simp only [mul_assoc,cut_right J h]
  rw [← edge_cut_nested hc X he k,← edge_cut_nested hc Y he k,eq]
  have a := (J.cut_band d).contraction
  exact (edge_aux_mul (edge_aux_mul (edge_aux_mul (edge_aux_mul a le_rfl)
    (edgeTail_le J hz e)) le_rfl) a).trans_eq (by ring)

theorem edge_factorial (k : ℕ) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) :
    t^k * Real.exp (-t*u) ≤ (k.factorial:ℝ)/u^k := by
  have hf := Real.pow_div_factorial_le_exp _ (mul_nonneg ht hu.le) k
  rw [neg_mul,Real.exp_neg,le_div_iff₀ (by positivity), mul_right_comm,
    ← mul_pow, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp hf |>.trans_eq (mul_comm _ _)

theorem edge_power (k : ℕ) {t u : ℝ} (ht : 0 ≤ t) (hu : 1 ≤ u) :
    t^(k+2) * ((1+(u+1))^k * Real.exp (-t*u)) ≤
      (3^k * ((k+2).factorial:ℝ)) / u^2 := by
  have hp : 0 < u := by linarith
  rw [mul_left_comm]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (show 1+(u+1) ≤ 3*u by linarith) _)
    (edge_factorial _ ht hp) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow,pow_add]
  field_simp
  ring

#print axioms XuGap.EnergyUnits.edgeTail_le
#print axioms XuGap.EnergyUnits.edge_aux_mul
#print axioms XuGap.EnergyUnits.edgeStage_step
#print axioms XuGap.EnergyUnits.edge_factorial
#print axioms XuGap.EnergyUnits.edge_power

end EnergyUnits
end XuGap
