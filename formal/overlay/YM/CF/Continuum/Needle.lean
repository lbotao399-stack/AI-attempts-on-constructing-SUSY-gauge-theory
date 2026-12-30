--@upstream 1 4
/-! # The reference background

The reference is the trivial background. All momenta are then at least `pinch N`, for every color of the adjoint.
The construction this port starts from uses a tuned flat background with one light fermion mode, to detect a current.
In the adjoint representation light modes come in pairs of opposite color weight and momentum, and their
contributions to that current cancel. Nothing later depends on the detection, so it is left out here. -/
--@upstream 10 16
variable {N : Side}
def needles (_ : Side) : Candle := fun _ => ⟨0,by simp⟩
lemma rise_needles (s : Slot) (i : Axis) : Kea.rise (needles N) s i=0 := by
  obtain ⟨g,k⟩ := s; fin_cases k <;> simp [Kea.rise,Kea.pulse,freqD,needles]
def needlesView (N : Side) : Slide N (needles N) where
  u x := ⟨Kea.rise (needles N) x,(pi_norm_le_iff_of_nonneg (pinch_pos _).le).mpr fun i => by
    rw [rise_needles,norm_zero]; exact (pinch_pos _).le⟩
  z _ := 0
  f x := by funext i; simp
lemma every_mode (s : Stag N) : pinch N/4 ≤ ‖Kea.angle (needlesView N) s‖ := by
  apply le_trans ?_ (norm_le_pi_norm _ 0)
  have h : Kea.angle (needlesView N) s 0=pm s.1 0 := by simp [Kea.angle,needlesView,rise_needles]
  have := cohere (s.1 0); have := pinch_pos N
  rw [h,Real.norm_eq_abs]; change _ ≤ |Lat.principal (s.1 0)|; linarith
lemma needlesSlow (N : Side) : speedB (needles N) (More N) := by
  intro i k; change |(0:ℝ)| ≤ _; rw [abs_zero]; positivity
end YM.CF.Window
