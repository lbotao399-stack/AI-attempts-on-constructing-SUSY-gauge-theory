import LocalBounds.TimelikeRegion

/-!
A boost of parameter e maps the small band e into the fixed band.
The proof uses the positive-cone statement for each vector, without
a global null set on the possibly nonseparable spectral space.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Model H η}
    {g : Generators m} {K : Set Four} {d : ℝ}

theorem Compose.boost_energy {n : Spatial} (hn : ‖n‖ = 1)
    {e : ℝ} (he : e ∈ Ioc (0:ℝ) 1) {p : Four} (hf : ‖p.2‖ ≤ p.1) (hp : p.1 ≤ e) :
    (boost n e p).1 ≤ 1 := by
  have ep := he.1
  have eu := he.2
  have hz : ⟪n,p.2⟫_ℝ ≤ p.1 := by
    refine le_trans (abs_le.mp (abs_real_inner_le_norm n p.2)).2 ?_
    rw [hn,one_mul]
    exact hf
  have h : e ≤ 1/e := (le_div_iff₀ ep).mpr (by nlinarith)
  have v := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hz)
  change (e * (p.1 - ⟪n,p.2⟫_ℝ) + (p.1+⟪n,p.2⟫_ℝ)/e)/2 ≤ 1
  calc
    _ ≤ (1/e * (p.1 - ⟪n,p.2⟫_ℝ) + (p.1+⟪n,p.2⟫_ℝ)/e)/2 := by linarith
    _ = p.1/e := by ring
    _ ≤ 1 := (div_le_one ep).mpr hp

omit [CompleteSpace H] in
theorem Compose.boost_low (B : Boosts S) {n : Spatial} (hn : ‖n‖ = 1)
    {e : ℝ} (he : e ∈ Ioc (0:ℝ) 1) {d : ℝ} (hd : 1 ≤ d) (v : H) :
    S.P d (B.V n e (S.P e v)) = B.V n e (S.P e v) := by
  classical
  have hm : MeasurableSet (low d) := measurableSet_le measurable_fst measurable_const
  have hc : Continuous (boost n e) := by unfold boost; fun_prop
  change S.proj (low d) _ = _
  rw [B.projection hn he.1 _ hm]
  apply congrArg (B.V n e)
  apply S.W.injective
  apply Lp.ext
  filter_upwards [S.proj_apply (hc.measurable hm) (S.P e v),S.P_apply e v,B.cone v]
    with a hx hy hz
  rw [hx,hy]
  by_cases hk : (S.k a).1 ≤ e
  · rcases hz with hf | hf
    · have hu : S.k a ∈ boost n e ⁻¹' low d := le_trans (boost_energy hn he hf hk) hd
      rw [if_pos hu]
    · simp [hf]
  · simp [hk]

theorem Compose.boost_low_physical (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) {n : Spatial} (hn : ‖n‖ = 1)
    {e : ℝ} (he : e ∈ Ioc (0:ℝ) 1) {d : ℝ} (hd : 1 ≤ d) (v : H) :
    s.P d (B.V n e (s.P e v)) = B.V n e (s.P e v) := by
  rw [physical_cut g B action (zero_le_one.trans hd),physical_cut g B action he.1.le]
  exact boost_low B hn he hd v

omit [CompleteSpace H] in
theorem Compose.inverse_boost_inner (B : Boosts S) {n : Spatial} (hn : ‖n‖ = 1)
    {e : ℝ} (he : 0 < e) (u v : H) :
    ⟪u,B.V n (1/e) v⟫_ℂ = ⟪B.V n e u,v⟫_ℂ := by
  have hu : B.V n e (B.V n (1/e) v) = v := by
    rw [← B.mul n hn e (1/e) he (one_div_pos.mpr he),mul_one_div_cancel he.ne',B.unit n hn]
  rw [← (B.V n e).inner_map_map u (B.V n (1/e) v),hu]

#print axioms XuGap.Compose.boost_energy
#print axioms XuGap.Compose.boost_low
#print axioms XuGap.Compose.boost_low_physical
#print axioms XuGap.Compose.inverse_boost_inner
end XuGap
