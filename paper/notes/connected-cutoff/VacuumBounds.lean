import FlowAction

/-! A volume-independent shift of inverse coupling sandwiches the full
hard gauge density. The same order survives integration of the massless
gluino in its fixed orientation, even in the presence of zero modes. -/
namespace Paper.ConnectedCutoff
open YM YM.CF YM.WilsonStartup YM.Wilson MeasureTheory
open scoped ContDiff ComplexOrder
noncomputable section
variable {N : ℕ+} {B : RG.Clip} {t b : ℝ}

/-- Keep the Wilson price inside the estimate. -/
theorem relative_surplus (u : SU.E) (hu : SU.group.chord u ≤ t) :
    surplus u ≤ t^4 / 8 * SU.group.price u := by
  refine (surplus_bound u).2.trans ?_
  calc
    _ = SU.group.chord u ^ 4 / 8 * SU.group.price u := by
        rw [show SU.group.chord u ^ 6 = SU.group.chord u ^ 4 * SU.group.chord u ^ 2 by ring,
          SU.group.chord_price]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (SU.group.chord_nonneg u) hu 4) (by norm_num))
      (SU.group.price_range u).1

theorem bare_sandwich (hB : B.direct ≤ 1) (U : Config SU.group N)
    (hu : ∀ p, SU.group.chord (YM.Lattice.faceValue U p) ≤ t) :
    (1 - (1-B.direct) * (t^4/8)) * energy U ≤ bareGauge B U ∧
    bareGauge B U ≤ energy U := by
  rw [bareGauge,bare_conjugate,add_self_div_two]
  unfold bareRen energy Design.bulk
  have hpos := sub_nonneg.mpr hB
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun p _ => ?_
    unfold WilsonStartup.residual
    linarith only [mul_le_mul_of_nonneg_left (relative_surplus _ (hu p)) hpos]
  · refine Finset.sum_le_sum fun p _ => ?_
    exact sub_le_self _ (mul_nonneg hpos (surplus_bound _).1)

def hardWilson (t b : ℝ) := actionCutoff t b (fun z => 1-z/2)

theorem hardWilson_weight (b t : ℝ) (U : GaugeField (N*2)) :
    wilsonWeight 0 (hardWilson t b) U =
      if ∀ p, SU.group.chord (YM.Lattice.faceValue (portLinks U) p) ≤ t
      then Real.exp (-(b * energy (G:=SU.group) (portLinks U))) else 0 := by
  let D : RG.Clip := ⟨1,1/32,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
  have e : flowAction D = (fun z => 1-z/2) := by funext z; simp [flowAction,D]
  have a : bareGauge D (portLinks U) = energy (G:=SU.group) (portLinks U) := by
    rw [bareGauge,bare_conjugate,add_self_div_two]
    simp [bareRen,Design.bulk,D]
  simpa only [hardWilson,e,a] using bare_weight D b t U

theorem density_sandwich (hB : B.direct ≤ 1) (hb : 0 ≤ b) (t : ℝ)
    (U : GaugeField (N*2)) :
    wilsonWeight 0 (hardWilson t b) U ≤
      wilsonWeight 0 (actionCutoff t b (flowAction B)) U ∧
    wilsonWeight 0 (actionCutoff t b (flowAction B)) U ≤
      wilsonWeight 0 (hardWilson t (b * (1-(1-B.direct)*(t^4/8)))) U := by
  rw [hardWilson_weight,bare_weight,hardWilson_weight]
  split_ifs with h
  · obtain ⟨h₁,h₂⟩ := bare_sandwich hB (portLinks U) h
    rw [mul_assoc b]
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h₂ hb)),
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h₁ hb))⟩
  · exact ⟨le_rfl,le_rfl⟩

theorem collar_regular (hs : t ≤ 1/2000) {U : GaugeField (N*2)} (h : U ∈ collar N t) :
    Regular (fermionLinks U) := by
  have hp (x i j) (hij : i ≠ j) : size (plaquette U x i j) ≤ t := by
    rcases lt_or_gt_of_ne hij with hij|hji
    · exact h (x,i,j) hij
    · rw [plaquette_flip,size_inv]
      exact h (x,j,i) hji
  intro x i j hij
  have h1 := loop_size U hp x hij
  have h2 := adjoint_near (plaquette (fermionLinks U) x i j)
  change _ ≤ 2 * size _ at h2
  linarith

private theorem vacuum_mono {c d : SU2 → ℝ}
    (hc : Integrable (reading (N:=N) 0 c (fun _ => 1)) (gaugeMeasure (N*2)))
    (hd : Integrable (reading (N:=N) 0 d (fun _ => 1)) (gaugeMeasure (N*2)))
    (hle : ∀ U : GaugeField (N*2), wilsonWeight 0 c U ≤ wilsonWeight 0 d U)
    (hr : ∀ U : GaugeField (N*2), wilsonWeight 0 c U ≠ wilsonWeight 0 d U →
      Regular (fermionLinks U)) :
    latticeIntegral (N:=N) 0 c (fun _ => 1) / massIntegral N ≤
    latticeIntegral (N:=N) 0 d (fun _ => 1) / massIntegral N := by
  unfold latticeIntegral
  rw [← integral_div,← integral_div]
  refine integral_mono (hc.div_const _) (hd.div_const _) ?_
  intro U
  change reading (N:=N) 0 c (fun _ => 1) U / massIntegral N ≤
      reading (N:=N) 0 d (fun _ => 1) U / massIntegral N
  simp only [reading,mul_one]
  by_cases h : wilsonWeight 0 c U = wilsonWeight 0 d U
  · rw [h]
  have hg := gluino_berezin (opposite N) (fermionLinks U) (hr U h) 0
  rw [massless] at hg
  simp only [hg, ← mul_assoc, mul_div_cancel_right₀ _ mass_ne]
  have hn := Complex.le_def.mp (gluino_nonneg (opposite N) _ (hr U h))
  rw [Complex.le_def]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul,sub_zero,add_zero,← hn.2, Complex.zero_im,mul_zero]
  exact ⟨mul_le_mul_of_nonneg_right (hle U) hn.1,trivial⟩

/-- Only the oriented vacuum has this order property. -/
theorem vacuum_sandwich (N : ℕ+) (hB : B.direct ≤ 1) (hb : 0 ≤ b)
    (ht : 0 < t) (hs : t ≤ 1/2000) :
    latticeIntegral (N:=N) 0 (hardWilson t b) (fun _ => 1) / massIntegral N ≤
      latticeIntegral (N:=N) 0 (actionCutoff t b (flowAction B)) (fun _ => 1) / massIntegral N ∧
    latticeIntegral (N:=N) 0 (actionCutoff t b (flowAction B)) (fun _ => 1) / massIntegral N ≤
      latticeIntegral (N:=N) 0 (hardWilson t (b * (1-(1-B.direct)*(t^4/8)))) (fun _ => 1) /
        massIntegral N := by
  have h (d : ℝ) : Integrable (reading (N:=N) 0 (hardWilson t d) (fun _ => 1)) (gaugeMeasure (N*2)) :=
    (action_finite (N:=N) (b:=d) (f:=fun z => 1-z/2) (by fun_prop) ht hs (tame_const 1)).1
  have q := (action_finite (N:=N) (b:=b) (flowAction_smooth B) ht hs (tame_const 1)).1
  refine ⟨vacuum_mono (h b) q (fun U => (density_sandwich hB hb t U).1) ?_,
    vacuum_mono q (h _) (fun U => (density_sandwich hB hb t U).2) ?_⟩
  all_goals
    intro U hu
    apply collar_regular hs
    by_contra hbad
    have hx := mt (faceMask_iff U t).mp hbad
    exact hu (by simp only [hardWilson_weight,bare_weight,if_neg hx])

end
end Paper.ConnectedCutoff
