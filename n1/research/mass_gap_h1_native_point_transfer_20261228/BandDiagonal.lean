import D4Bridge.FixedEnergy

/-! Recover the exact energy interval from diagonal probabilities alone. The zero energy atom is subtracted using the same spectral resolution. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ (Bool × W))

omit [CompleteSpace H] in
theorem interval_square {d : ℝ} (hd : 0 ≤ d) (x : H) :
    ‖J.cut d x‖ ^ 2 - ‖J.cut 0 x‖ ^ 2 = ‖J.cut d x - J.cut 0 x‖ ^ 2 := by
  have fe : J.cut d (J.cut 0 x) = J.cut 0 x :=
    congrArg (fun A : H →L[ℂ] H => A x) (J.larger 0 d hd)
  have h : ⟪J.cut d x,J.cut 0 x⟫_ℂ = ⟪J.cut 0 x,J.cut 0 x⟫_ℂ := by
    rw [(J.cut_band d).hermitian,fe,(J.cut_band 0).hermitian,(J.cut_band 0).idem]
  rw [norm_sub_sq (𝕜 := ℂ),h,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]
  ring

omit [CompleteSpace H] in
theorem cut_diagonal_iff {d : ℝ} (hd : 0 ≤ d) (w : ℕ → H) (dense : DenseRange w) :
    (∀ j, ‖J.cut d (w j)‖ ^ 2 = ‖J.cut 0 (w j)‖ ^ 2) ↔ J.cut d = J.cut 0 := by
  constructor
  · intro h
    have a (j : ℕ) : J.cut d (w j) = J.cut 0 (w j) := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [← interval_square hd,h,sub_self]
    exact ContinuousLinearMap.ext (fun x => congrFun (dense.equalizer
      (J.cut d).continuous (J.cut 0).continuous (funext a)) x)
  · intro h
    simp [h]

theorem fixed_by_counts (h : sectorConclusion Z) {d : ℝ} (hd : 0 < d)
    (w : ℕ → H) (dense : DenseRange w) :
    fixedEnergy Z d ↔ (∀ j, ‖J.cut d (w j)‖ ^ 2 = ‖J.cut 0 (w j)‖ ^ 2) := by
  rw [fixed_energy_iff Z h hd,cut_diagonal_iff hd.le w dense]
  constructor
  · intro hz
    exact ContinuousLinearMap.ext (fun x => J.cut_kernel hd.le x (by rw [hz]; rfl))
  · intro hz
    obtain ⟨e,he,_,_,h₀,_⟩ := h
    have z := lower_energy_zero he.le h₀
    have a := J.cut_HP d d
    rw [min_self,hz,J.cut_HP,min_eq_left hd.le,z] at a
    exact a.symm

#print axioms XuGap.NativeSchwartz.interval_square
#print axioms XuGap.NativeSchwartz.cut_diagonal_iff
#print axioms XuGap.NativeSchwartz.fixed_by_counts
end XuGap.NativeSchwartz
