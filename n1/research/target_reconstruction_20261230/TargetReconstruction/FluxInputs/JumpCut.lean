import TargetReconstruction.FluxInputs.JumpRamp
open Complex MeasureTheory Filter Set Paper Function
open scoped Topology ContDiff
noncomputable section
namespace TargetReconstruction.Flux.Jump
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Theory V} {k : ℕ}

structure Window (e : ℝ) (l : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ l
  small : tsupport l ⊆ Icc (-(2*e)) (2*e)
  unit : ∀ t, |t| < e → l t = 1
  bound : ∀ t, |l t| ≤ 1

variable {e : ℝ} {l : ℝ → ℝ}

/-- The plateau has compact support. -/
theorem Window.compact (h : Window e l) : HasCompactSupport l :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h.small

/-- The derivative is supported off the middle of the plateau. -/
theorem Window.off (h : Window e l) (he : 0 < e) {t : ℝ} (ht : t ∈ tsupport (deriv l)) :
    t ≠ 0 := by
  rintro rfl
  have c : ∀ᶠ t : ℝ in 𝓝 0, |t| < e :=
    (isOpen_lt continuous_abs continuous_const).eventually_mem (by simpa)
  apply notMem_tsupport_iff_eventuallyEq.mpr _ ht
  filter_upwards [c] with x hx
  exact deriv_zero_near (eventually_of_mem
    ((isOpen_lt continuous_abs continuous_const).mem_nhds hx) h.unit)

/-- A continuous function on the ramp support is integrable against the ramp derivative. -/
theorem rise_integrable {a b : ℝ} (h : a < b) {g : ℝ → ℂ}
    (hc : ∀ t ∈ Icc a b, ContinuousAt g t) :
    Integrable fun t => ((deriv (rise a b) t : ℝ) : ℂ) * g t :=
  weighted_int ((rise_smooth a b).continuous_deriv (by simp))
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (rise_supp h))
    (fun _ ht => hc _ (rise_supp h ht))

/-- Smooth plateaux approximate the difference of the endpoint evaluations. -/
theorem approximate (he : 0 < e) {g : ℝ → ℂ}
    (hc : ∀ t, |t| ≤ 2*e → t ≠ 0 → ContinuousAt g t) {η : ℝ} (hη : 0 < η) :
    ∃ l, Window e l ∧
    ‖(g e - g (-e)) + (∫ t, ((deriv l t : ℝ) : ℂ) * g t)‖ ≤ η + η := by
  obtain ⟨r,hr,h1⟩ := Metric.continuousAt_iff.mp
    (hc e (by rw [abs_of_pos he]; linarith) he.ne') η hη
  obtain ⟨s,hs,h2⟩ := Metric.continuousAt_iff.mp
    (hc (-e) (by rw [abs_neg,abs_of_pos he]; linarith) (by linarith)) η hη
  obtain ⟨d,hd,h⟩ := exists_between (show 0 < min e (min r s) by positivity)
  simp only [lt_min_iff] at h
  let a := -e-d
  let b := e+d
  have ha : a < -e := by unfold a; linarith
  have hb : e < b := by unfold b; linarith
  have ca (t : ℝ) (ht : t ∈ Icc a (-e)) : ContinuousAt g t := by
    simp only [mem_Icc,a] at ht
    exact hc t (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith)
  have cb (t : ℝ) (ht : t ∈ Icc e b) : ContinuousAt g t := by
    simp only [mem_Icc,b] at ht
    exact hc t (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith)
  let l := fun x => rise a (-e) x - rise e b x
  refine ⟨l, ⟨(rise_smooth _ _).sub (rise_smooth _ _),?_,?_,?_⟩, ?_⟩
  · apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra hn
    apply ht
    simp only [mem_Icc,not_and_or,not_le] at hn
    rcases hn with h'|h'
    · unfold l
      rw [rise_lo ha (by unfold a; linarith : t ≤ a),
        rise_lo hb (by linarith), sub_self]
    · simp [l, rise_hi ha (by linarith : -e ≤ t), rise_hi hb (by unfold b; linarith : b ≤ t)]
  · intro t ht
    simp [l, rise_hi ha (abs_lt.mp ht).1.le, rise_lo hb (abs_lt.mp ht).2.le]
  · intro t
    unfold l rise
    exact abs_sub_le_iff.mpr ⟨by linarith [Real.smoothTransition.nonneg ((t-e)/(b-e)),
      Real.smoothTransition.le_one ((t-a)/(-e-a))], by
      linarith [Real.smoothTransition.nonneg ((t-a)/(-e-a)), Real.smoothTransition.le_one ((t-e)/(b-e))]⟩
  · have ea := rise_approx ha (v:=g (-e)) (η:=η) ca (fun t ht => by
      rw [← dist_eq_norm]
      refine le_of_lt (h2 ?_)
      simp only [mem_Icc,a] at ht
      rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    have eb := rise_approx hb (v:=g e) (η:=η) cb (fun t ht => by
      rw [← dist_eq_norm]
      refine le_of_lt (h1 ?_)
      simp only [mem_Icc,b] at ht
      rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    have dl (t : ℝ) : deriv l t = deriv (rise a (-e)) t - deriv (rise e b) t :=
      deriv_fun_sub ((rise_smooth _ _).differentiable (by simp) t)
        ((rise_smooth _ _).differentiable (by simp) t)
    simp only [dl, ofReal_sub, sub_mul]
    rw [integral_sub (rise_integrable ha ca) (rise_integrable hb cb)]
    convert (norm_sub_le _ _).trans (add_le_add ea eb) using 2
    all_goals first | rfl | abel


end TargetReconstruction.Flux.Jump
end
