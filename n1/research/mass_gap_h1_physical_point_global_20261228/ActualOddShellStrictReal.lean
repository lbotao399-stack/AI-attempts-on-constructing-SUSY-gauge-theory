import XuGap.ConeBand
import XuGap.ScaledField
noncomputable section
open Filter Topology
namespace XuGap
variable {Y : Type*} [NormedAddCommGroup Y] {f : ℝ → ℕ → Y}
theorem actualTelescope_head_real (a:ℝ)
    (h:∀ m,Tendsto (fun E=>‖f E m-f E (m+1)‖/E^a) (𝓝[>] 0) (𝓝 0)) (n:ℕ) :
    Tendsto (fun E=>‖f E 0-f E n‖/E^a) (𝓝[>] 0) (𝓝 0) := by
  induction n with
  | zero=>simp
  | succ n ih=>
    have h' := ih.add (h n)
    rw [add_zero] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
    · filter_upwards [low_energy] with E he
      exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg he.1.le _)
    filter_upwards [low_energy] with E he
    rw [← add_div]
    exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) (Real.rpow_nonneg he.1.le _)

theorem actualTelescope_strict_real (a:ℝ) {K:ℝ}
    (b:∀ E:ℝ,0<E→E≤1/8→∀ n,‖f E n‖≤K*(1/2:ℝ)^(3*n)*E^a)
    (h:∀ m,Tendsto (fun E=>‖f E m-f E (m+1)‖/E^a) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun E=>‖f E 0‖/E^a) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    filter_upwards [low_energy] with E he
    exact ht.trans_le (div_nonneg (norm_nonneg _) (Real.rpow_nonneg he.1.le _))
  intro t ht
  have htail : Tendsto (fun n:ℕ=>K*(1/2:ℝ)^(3*n)) atTop (𝓝 0) := by
    simp_rw [pow_mul]
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤(1/2)^3)
        (by norm_num)).const_mul K
  obtain ⟨n,hn⟩ := (htail.eventually (gt_mem_nhds (half_pos ht))).exists
  filter_upwards [low_energy,(actualTelescope_head_real a h n).eventually (gt_mem_nhds (half_pos ht))]
    with E he hg
  have hb := (div_le_iff₀ (Real.rpow_pos_of_pos he.1 _)).mpr (b E he.1 he.2 n)
  change K*(1/2:ℝ)^(3*n)<t/2 at hn
  change ‖f E 0-f E n‖/E^a<t/2 at hg
  have hx := div_le_div_of_nonneg_right (norm_sub_norm_le (f E 0) (f E n)) (Real.rpow_nonneg he.1.le a)
  rw [sub_div] at hx
  linarith

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : ℝ→H→L[ℂ] H} {Ω:H} {T:ShellTranslations P Ω} {A:ℝ→H→L[ℂ] H}
theorem OuterBands.tail_real (u:OuterBands T A) (a:ℝ)
    (h:∀ E:ℝ,0<E→E≤1/8→Tendsto (T.innerCut A E) atTop (𝓝 0))
    {C:ℝ} (hc:0≤C)
    (b:∀ E:ℝ,0<E→E≤1/8→∀ s:ℝ,0<s→s≤1→‖T.read centerRing.test A E s‖≤C*E^a*s^((3:ℝ)/2))
    {E:ℝ} (he:0<E) (hu:E≤1/8) (n:ℕ) :
    ‖T.innerCut A E n‖≤(8/7)*(C*E^a)*(1/2:ℝ)^(3*n) := by
  refine low_shell_sum _ (by positivity) (fun m=>?_) (h E he hu) n
  rw [u.step he hu,← shell_power_exact]
  exact b E he hu _ (shrinkingTransfer_pos zero_lt_one m) (shrinkingTransfer_le m)
theorem OuterBands.bound_real (u:OuterBands T A) (a:ℝ)
    (h:∀ E:ℝ,0<E→E≤1/8→Tendsto (T.innerCut A E) atTop (𝓝 0))
    {C:ℝ} (hc:0≤C)
    (b:∀ E:ℝ,0<E→E≤1/8→∀ s:ℝ,0<s→s≤1→‖T.read centerRing.test A E s‖≤C*E^a*s^((3:ℝ)/2))
    {E:ℝ} (he:0<E) (hu:E≤1/8) :
    ‖A E‖≤(8/7*C)*E^a := by
  simpa only [u.start he hu,Nat.mul_zero,pow_zero,mul_one,mul_assoc] using
    u.tail_real a h hc b he hu 0

theorem OuterBands.strict_real (u:OuterBands T A) (a:ℝ)
    (h:∀ E:ℝ,0<E→E≤1/8→Tendsto (T.innerCut A E) atTop (𝓝 0))
    {C:ℝ} (hc:0≤C)
    (b:∀ E:ℝ,0<E→E≤1/8→∀ s:ℝ,0<s→s≤1→‖T.read centerRing.test A E s‖≤C*E^a*s^((3:ℝ)/2))
    (hp:∀ E:ℝ,0<E→‖P E‖≤1)
    (v:∀ s:ℝ,0<s→s≤1→Tendsto (fun E=>‖P E (T.read centerRing.test A E s Ω)‖/E^a) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun E=>‖P E (A E Ω)‖/E^a) (𝓝[>] 0) (𝓝 0) := by
  let f := fun E n=>P E (T.innerCut A E n Ω)
  have g : Tendsto (fun E=>‖f E 0‖/E^a) (𝓝[>] 0) (𝓝 0) := by
    refine actualTelescope_strict_real a (K:=8/7*C*‖Ω‖) ?_ ?_
    · intro E he hu n
      refine (vacuumRead_bound _ (hp E he) Ω).trans
        ((mul_le_mul_of_nonneg_right (u.tail_real a h hc b he hu n) (norm_nonneg Ω)).trans_eq ?_)
      ring
    intro m
    refine (v _ (shrinkingTransfer_pos zero_lt_one m) (shrinkingTransfer_le m)).congr' ?_
    filter_upwards [low_energy] with E he
    simp only [f,← map_sub,← ContinuousLinearMap.sub_apply,u.step he.1 he.2]
  refine g.congr' ?_
  filter_upwards [low_energy] with E he
  simp only [f,u.start he.1 he.2]

#print axioms XuGap.actualTelescope_head_real
#print axioms XuGap.actualTelescope_strict_real
#print axioms XuGap.OuterBands.tail_real
#print axioms XuGap.OuterBands.bound_real
#print axioms XuGap.OuterBands.strict_real
end XuGap
