import ChargeLimit.TimeStencil

/-! Finite order remainder on a specified closed interval.
No information outside the stencil or beyond its order is used. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}

lemma diff_deriv (hh : 0 ≤ h)
    (ha : ∀ u ∈ Icc t (t+n*h), HasDerivAt f (g u) u) :
    HasDerivAt (Δ n h f) (Δ n h g t) t := by
  induction n generalizing t with
  | zero => exact ha t (by simp)
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at ha
    have h₁ := ih (t:=t) (fun u hu => ha u ⟨hu.1,by linarith [hu.2]⟩)
    have h₂ := ih (t:=t+h) (fun u hu => ha u ⟨by linarith [hu.1],by linarith [hu.2]⟩)
    exact h₁.sub (h₂.comp_add_const t h)

/-- Jets are tested on the interval joining the samples. -/
structure Jet (n : ℕ) (f : ℝ → ℝ) (I : Set ℝ) (M : ℝ) : Prop where
  diff : ∀ k < n, ∀ u ∈ I, DifferentiableAt ℝ (iteratedDeriv k f) u
  bound : ∀ u ∈ I, |iteratedDeriv n f u| ≤ M

lemma Jet.mono {I J : Set ℝ} (a : Jet n f I M) (b : J ⊆ I) : Jet n f J M :=
  ⟨fun k hk u hu => a.diff k hk u (b hu),fun u hu => a.bound u (b hu)⟩

lemma Jet.next {I : Set ℝ} (a : Jet (n+1) f I M) : Jet n (deriv f) I M := by
  constructor
  · intro k hk
    rw [← iteratedDeriv_succ']
    exact a.diff _ (Nat.succ_lt_succ hk)
  · intro u hu
    rw [← iteratedDeriv_succ']
    exact a.bound _ hu

theorem Jet.remainder (hh : 0 ≤ h) (a : Jet n f (Icc t (t+n*h)) M) :
    |Δ n h f t| ≤ M*h^n := by
  induction n generalizing f t with
  | zero => simpa using a.bound t (by simp)
  | succ n ih =>
    have hi (u : ℝ) (hu : u ∈ Icc t (t+h)) :
        Icc u (u+n*h) ⊆ Icc t (t+(↑(n+1 : ℕ))*h) := by
      refine Icc_subset_Icc hu.1 ?_
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith [hu.2]
    have hd (u : ℝ) (hu : u ∈ Icc t (t+h)) :
        HasDerivWithinAt (Δ n h f) (Δ n h (deriv f) u) (Icc t (t+h)) u := by
      apply HasDerivAt.hasDerivWithinAt
      refine diff_deriv hh (fun v hv => DifferentiableAt.hasDerivAt ?_)
      simpa only [iteratedDeriv_zero] using a.diff 0 (Nat.succ_pos _) v (hi u hu hv)
    have hb (u : ℝ) (hu : u ∈ Icc t (t+h)) : ‖Δ n h (deriv f) u‖ ≤ M*h^n := by
      rw [Real.norm_eq_abs]
      exact ih (a.next.mono (hi u hu))
    have he := (convex_Icc t (t+h)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
    rw [norm_sub_rev,add_sub_cancel_left,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hh] at he
    rwa [diff_succ,pow_succ,← mul_assoc]

end ChargeLimit.VacuumSign
