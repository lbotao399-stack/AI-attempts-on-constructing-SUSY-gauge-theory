import HeatSmear

/-!
# Separation on variable physical bands rules out bad weighted suprema
-/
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

variable {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ : ℝ} {b : ℕ} {u E : ℕ → ℝ}

theorem heat_lift_decay {hg : S.cut 0 Ω = Ω} (hc : heatCompatible S R)
    (hm : heatMeasured S Ω Q A) (hs : heatShort hg Q R c) (cp : 0 ≤ c)
    (hv : ∀ j : ℕ, Tendsto (fun i => ‖star (heatScaled R (u i) (E i) j) Ω‖) atTop (𝓝 0))
    (h : ∀ i, heatSelection R δ b (u i) (E i)) (hu : Tendsto u atTop atTop)
    (hp : ∀ i, 0 < E i) (g : TimeTest) :
    Tendsto (fun i => S.cut (E i) * (heatCuts hg (hp i)).column (heat_lift_growth hc (h i)) g)
      atTop (𝓝 0) := by
  let a := fun i => heatCuts hg (hp i)
  have k := fun i => heat_lift_growth hc (h i)
  refine D5.uniform_separation (P := fun i => S.cut (E i)) (Ω := fun _ => Ω)
    (M := 2 * liftCost 2 b g) (C := A)
    (Eventually.of_forall fun i => ⟨heat_hermitian S _,(S.cut_band _).contraction⟩) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with η hη
  intro ε hε
  have hr := half_pos hη.1
  have hr' : 2*(η/2) ≤ 1 := by linarith [hη.2]
  obtain ⟨f,hf,he,hn,hz⟩ := short_column a k (by norm_num) hv g hr hε
  refine ⟨fun i => (a i).column (k i) f, fun i => (a i).daggerVacuum (k i) hf,hz,?_⟩
  filter_upwards [heat_short_scaled hs cp hu h hp hr hr' f hf] with i hi
  let r := 2*(η/2)/E i
  have rp : 0 < r := div_pos (mul_pos (by norm_num) hr) (hp i)
  have rad : E i * r = η := by
    unfold r
    rw [mul_div_cancel₀ _ (hp i).ne',mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine ⟨?_,hn i,Q r,?_,?_⟩
  · rw [← mul_sub]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (S.cut_band _).contraction).trans (he i).le)
  · intro L hl e i' n
    have m := hm _ _ (hp i) rp (rad.trans_le hη.2) L hl e i' n
    rwa [rad] at m
  · dsimp only at hi
    rw [(a i).full_eq (k i),(a i).dagger_eq (k i) hf] at hi
    exact hi

theorem heat_impossible_decay {hg : S.cut 0 Ω = Ω} (hc : heatCompatible S R)
    (hm : heatMeasured S Ω Q A) (hs : heatShort hg Q R c) (cp : 0 ≤ c)
    (hv : ∀ j : ℕ, Tendsto (fun i => ‖star (heatScaled R (u i) (E i) j) Ω‖) atTop (𝓝 0))
    (h : ∀ i, heatSelection R δ b (u i) (E i)) (hu : Tendsto u atTop atTop) :
    False := by
  have hp (i) := zero_lt_one.trans_le (h i).2.1
  obtain ⟨g,hg'⟩ := exists_short_time 1 zero_le_one
  have z := (heat_lift_decay hc hm hs cp hv h hu hp (timeBump g)).norm
  rw [norm_zero] at z
  obtain ⟨i,hi⟩ := (z.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  have t := (heatCuts hg (hp i)).recover (heat_lift_growth hc (h i)) g hg'
  rw [heat_unit (h i)] at t
  exact (not_lt_of_ge t) ((mul_lt_mul_of_pos_left hi (by norm_num : (0:ℝ) < 2)).trans_eq
    (by norm_num))

theorem heat_lift {hg : S.cut 0 Ω = Ω} (hc : heatCompatible S R)
    (hm : heatMeasured S Ω Q A) (hs : heatShort hg Q R c) (cp : 0 ≤ c)
    (hb : heatBound S Ω R C p) (hd : δ < p)
    (h : ∀ i, heatSelection R δ b (u i) (E i)) (hu : Tendsto u atTop atTop)
    (hp : ∀ i, 0 < E i) (g : TimeTest) :
    Tendsto (fun i => S.cut (E i) * (heatCuts hg (hp i)).column (heat_lift_growth hc (h i)) g)
      atTop (𝓝 0) :=
  heat_lift_decay hc hm hs cp (heat_fixed_decay hg hc hb hd h hu) h hu hp g

theorem heat_impossible {hg : S.cut 0 Ω = Ω} (hc : heatCompatible S R)
    (hm : heatMeasured S Ω Q A) (hs : heatShort hg Q R c) (cp : 0 ≤ c)
    (hb : heatBound S Ω R C p) (hd : δ < p)
    (h : ∀ i, heatSelection R δ b (u i) (E i)) (hu : Tendsto u atTop atTop) :
    False :=
  heat_impossible_decay hc hm hs cp (heat_fixed_decay hg hc hb hd h hu) h hu

#print axioms XuGap.EnergyUnits.heat_lift_decay
#print axioms XuGap.EnergyUnits.heat_impossible_decay
#print axioms XuGap.EnergyUnits.heat_lift
#print axioms XuGap.EnergyUnits.heat_impossible

end EnergyUnits
end XuGap
