import ChargeLimit.FluxSwitch

/-! A family of strictly positive time bands determines every
value of a continuous slice on the open half-line. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {a b c e : ℝ} {P H : ℝ → ℝ}

lemma edge_anti (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (ha : 0 < a) (hab : a < b) (h : ∀ x ∈ Icc a b, f x ≤ g x) :
    edge g a b ≤ edge f a b := by
  have hi : uIcc a b ⊆ Ioi 0 := by
    rw [uIcc_of_le hab.le]
    exact fun _ hx => ha.trans_le hx.1
  exact intervalIntegral.integral_mono_on hab.le
    (((hg.mono hi).mul (shelf_deriv a b).continuousOn).intervalIntegrable)
    (((hf.mono hi).mul (shelf_deriv a b).continuousOn).intervalIntegrable)
    (fun x hx => mul_le_mul_of_nonpos_right (h x hx) (shelf_dec hab).deriv_nonpos)

lemma edge_le (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (he : ∀ a b : ℝ, 0 < a → a < b → edge g a b ≤ edge f a b)
    (ht : 0 < t) : f t ≤ g t := by
  by_contra! hn
  obtain ⟨u,hu,hf'⟩ := exists_between hn
  obtain ⟨v,hv,hv'⟩ := exists_between hf'
  have hl := (hg.continuousAt (isOpen_Ioi.mem_nhds ht)).eventually (gt_mem_nhds hu)
  have hr := (hf.continuousAt (isOpen_Ioi.mem_nhds ht)).eventually (lt_mem_nhds hv')
  obtain ⟨r,hr',hx⟩ := Metric.mem_nhds_iff.mp (hl.and hr)
  let b := t+r/2
  have hb : t < b := by unfold b; linarith
  have hm (x : ℝ) (hs : x ∈ Icc t b) : g x < u ∧ v < f x := by
    apply hx
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
    unfold b at hs
    linarith [hs.2]
  have h₁ := edge_anti hg (continuousOn_const (c:=u)) ht hb (fun x hs => (hm x hs).1.le)
  have h₂ := edge_anti (continuousOn_const (c:=v)) hf ht hb (fun x hs => (hm x hs).2.le)
  rw [edge_constant hb] at h₁ h₂
  exact (neg_lt_neg hv).not_ge (h₁.trans ((he t b ht hb).trans h₂))

theorem edge_unique (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (he : ∀ a b : ℝ, 0 < a → a < b → edge f a b = edge g a b) (ht : 0 < t) :
    f t = g t :=
  le_antisymm (edge_le hf hg (fun _ _ ha hb => (he _ _ ha hb).ge) ht)
    (edge_le hg hf (fun _ _ ha hb => (he _ _ ha hb).le) ht)

end ChargeLimit.VacuumSign
