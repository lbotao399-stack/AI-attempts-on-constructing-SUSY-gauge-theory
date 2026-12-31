import TargetReconstruction.Rotation.ConeCharacter

/-! # The spectral parameter and its image measure -/

namespace TargetReconstruction.Rotation.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {f : Space → ℂ} {X : Type} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m]
  {g : X → Space → ℂ}

private lemma regular_ae (h : ∀ x, Char (g x)) (mg : ∀ a, Measurable fun x => g x a)
    (c : ContinuousOn f {a | 0 ≤ a 3}) (i : ∀ a, 0 ≤ a 3 → f a = ∫ x, g x a ∂m) :
    ∀ᵐ x ∂m, g x (axis 3) ≠ 0 := by
  classical
  let bad (x : X) := if g x (axis 3) = 0 then (1:ℝ) else 0
  have mb : Measurable bad := Measurable.ite (measurableSet_eq_fun (mg _) measurable_const)
    measurable_const measurable_const
  have ib : Integrable bad m := .of_bound mb.aestronglyMeasurable 1
    (.of_forall fun x => by unfold bad; split <;> simp)
  have ib0 : 0 ≤ bad := fun x => by unfold bad; split <;> simp
  have z : (∫ x, bad x ∂m) ≤ (f 0).re - (f 0).re := by
    have t : Tendsto (fun t : ℝ => t • axis 3) (𝓝[>] 0) (𝓝[{a : Space | 0 ≤ a 3}] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (show Continuous (fun t : ℝ => t • axis 3) by fun_prop).continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
      · filter_upwards [self_mem_nhdsWithin] with u hu
        simpa using (le_of_lt (show 0 < u from hu))
    apply ge_of_tendsto (tendsto_const_nhds.sub ((Complex.continuous_re.tendsto _).comp ((c.continuousWithinAt (x := 0) (by simp)).tendsto.comp t)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have tp : 0 < t := ht
    have l : 0 ≤ (t • axis 3) 3 := by simpa using tp.le
    have ig (a : Space) (ha : 0 ≤ a 3) : Integrable (fun x => g x a) m :=
      .of_bound (mg a).aestronglyMeasurable 1 (.of_forall fun x => (h x).bd _ ha)
    change _ ≤ (f 0).re - (f (t • axis 3)).re
    rw [i _ le_rfl,i _ l,← sub_re,← integral_sub (ig _ le_rfl) (ig _ l)]
    change _ ≤ RCLike.re (∫ x, g x 0 - g x (t • axis 3) ∂m)
    have idif : Integrable (fun x => g x 0 - g x (t • axis 3)) m := (ig 0 le_rfl).sub (ig _ l)
    rw [← integral_re idif]
    refine integral_mono ib idif.re fun x => ?_
    change bad x ≤ (g x 0 - g x (t • axis 3)).re
    rw [(h x).zero,sub_re,one_re]
    unfold bad
    split
    next hx =>
      rcases time_cases (h x) with e|⟨E,_,e⟩
      · simp [e t tp]
      · have := e 1 zero_le_one
        simp [hx] at this
        exact (Complex.exp_ne_zero _ this.symm).elim
    next => exact sub_nonneg.mpr ((re_le_norm _).trans ((h x).bd _ l))
  have b := (integral_eq_zero_iff_of_nonneg ib0 ib).mp
    (le_antisymm (by simpa using z) (integral_nonneg ib0))
  filter_upwards [b] with x hx
  intro n
  simp [bad,n] at hx

private lemma parameter (g : Space → ℂ) (h : Char g) (l : g (axis 3) ≠ 0) :
    ∃ q : Space, q ∈ ConeAt 3 ∧ q 3 = -Real.log (g (axis 3)).re ∧
      (∀ μ ∈ J, Tendsto (quot fun v => g (v • axis μ)) (𝓝[>] 0) (𝓝 (I*q μ))) ∧
      ∀ a, 0 ≤ a 3 → g a = weight 3 (a 3) a q := by
  rcases time_cases h with e|⟨E,hE,e⟩
  · exact (l (by simpa using e 1 one_pos)).elim
  have p (μ) (hm : μ ∈ J) : ∃ p : ℝ, ∀ t : ℝ, g (t • axis μ) = cexp (t * (I*p)) :=
    space_char _ (by simp [h.zero]) (space_norm h hm)
      (fun s t => by rw [add_smul,h.add _ _ (spatial hm _).ge (spatial hm _).ge])
      (continuous_space h e hm)
  choose! k hk using p
  let q : Space := WithLp.toLp 2 (Function.update k 3 E)
  have q3 : q 3 = E := by simp [q]
  have a (μ) (hm : μ ∈ J) (t : ℝ) : g (t • axis μ) = cexp (t * (I*q μ)) := by
    simpa [q,Function.update_of_ne (Finset.mem_erase.mp hm).1] using hk μ hm t
  refine ⟨q, ⟨q3.symm ▸ hE,?_⟩,?_,?_,formula h e q q3 a⟩
  · rw [q3]; exact cone_bound h e _ a
  · have b := e 1 zero_le_one
    rw [one_smul] at b
    rw [q3,b,ofReal_re,Real.log_exp,neg_neg,one_mul]
  · intro μ hm; simp_rw [a μ hm]; exact quotient _

lemma represent (p : Pos f) (c : ContinuousOn f {a | 0 ≤ a 3})
    (bd : ∃ C, ∀ a : S, ‖f (a.val - flip a.val)‖ ≤ C) (d : FiniteLap f) :
    ∃ m : Measure Space, IsFiniteMeasure m ∧ m (ConeAt 3)ᶜ = 0 ∧
      ∀ a, 0 ≤ a 3 → f a = ∫ q, weight 3 (a 3) a q ∂m := by
  classical
  obtain ⟨X,mx,m,fin,g,h,mg,i⟩ := compact_measure p bd d
  have ae := regular_ae h mg c i
  choose! q hq using fun x => parameter (g x) (h x)
  have mq (μ) : AEMeasurable (fun x => q x μ) m := by
    by_cases e : μ = 3
    · subst μ
      exact (show Measurable (fun x => -Real.log (g x (axis 3)).re) from
        (mg _).re.log.neg).aemeasurable.congr (ae.mono fun x hx => (hq x hx).2.1.symm)
    have hm : μ ∈ J := Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩
    refine aemeasurable_of_tendsto_metrizable_ae (f := fun t x =>
      (quot (fun v => g x (v • axis μ)) t).im) (𝓝[>] (0:ℝ)) (fun t => ?_) ?_
    · exact (((measurable_const (a := t⁻¹)).smul ((mg (t • axis μ)).sub (measurable_const (a := (1:ℂ))))).im).aemeasurable
    · filter_upwards [ae] with x hx
      simpa [Function.comp_def] using (Complex.continuous_im.tendsto _).comp ((hq x hx).2.2.1 μ hm)
  have mQ : AEMeasurable q m := by
    have e : q = ∑ μ, (fun x => q x μ • axis μ) := by
      funext x; simp [Finset.sum_apply,expand]
    rw [e]
    exact Finset.aemeasurable_sum _ fun μ _ => (mq μ).smul aemeasurable_const
  refine ⟨m.map q,Measure.isFiniteMeasure_map _ _,?_,fun a ha => ?_⟩
  · have cl : MeasurableSet (ConeAt 3) := by
      have e : IsClosed (ConeAt 3) := by
        exact (isClosed_le (continuous_const (y := (0:ℝ))) (by fun_prop : Continuous fun q : Space => q 3)).inter
          (isClosed_le (by fun_prop : Continuous fun q : Space => ∑ μ ∈ J,q μ ^ 2) (by fun_prop : Continuous fun q : Space => q 3 ^ 2))
      exact e.measurableSet
    rw [Measure.map_apply_of_aemeasurable mQ cl.compl]
    exact ae_iff.mp (ae.mono fun x hx => (hq x hx).1)
  · rw [i a ha, integral_map mQ (show Continuous (weight 3 (a 3) a) by
      unfold weight; fun_prop).aestronglyMeasurable]
    exact integral_congr_ae (ae.mono fun x hx => (hq x hx).2.2.2 _ ha)

end
end TargetReconstruction.Rotation.Cone
