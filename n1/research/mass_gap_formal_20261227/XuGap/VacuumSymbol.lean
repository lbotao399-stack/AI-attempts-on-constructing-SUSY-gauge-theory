import XuGap.VacuumGluing

/-!
# The matrix symbol of the vacuum derivative

The right factor in the commutator vanishes by the support of the
vacuum. Its left factor is the bounded Pauli matrix on the band.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ : Measure Momentum}

omit [CompleteSpace H] in
theorem JointSpectrum.axis_ground (S : JointSpectrum H) (j : Fin 4) (e : ℝ) :
    S.axisMoment j e * S.cut 0 = 0 := by
  unfold JointSpectrum.axisMoment JointSpectrum.cut
  rw [← S.mul (momentum_bounded _ _) (energySymbol_bounded _)]
  apply ContinuousLinearMap.ext
  intro x
  apply S.future_zero ((momentum_bounded _ _).product (energySymbol_bounded _))
  intro p hp
  by_cases h : p.1 ≤ 0
  · have hz : p = 0 := Prod.ext (by change p.1 = 0; linarith [norm_nonneg p.2])
      (norm_eq_zero.mp (le_antisymm (hp.trans h) (norm_nonneg _)))
    simp [hz,momentumSymbol,component]
  · simp [energySymbol,h]

omit [CompleteSpace H] in
theorem JointSpectrum.pauli_ground (S : JointSpectrum H) {x : H} (h : S.cut 0 x = x)
    (i j : Fin 2) (e : ℝ) : S.pauli e i j x = 0 := by
  have a (k) : S.axisMoment k e x = 0 := by
    have b := congrArg (fun A : H →L[ℂ] H => A x) (S.axis_ground k e)
    simpa only [ContinuousLinearMap.mul_apply,h,ContinuousLinearMap.zero_apply] using b
  unfold JointSpectrum.pauli pauliEntry
  split_ifs <;> simp [a]

theorem pauli_value (k : Momentum) (i j : Fin 2) {e : ℝ}
    (hp : ‖(splitPosition k).2‖ ≤ k 0) (he : k 0 ≤ e) :
    pauliSymbol e i j (splitPosition k) = momentumPair k (spinUnit i) (spinUnit j) := by
  have h (l : Fin 4) : momentumSymbol l e (splitPosition k) = (k l : ℂ) := by
    rw [momentumSymbol,if_pos (show ‖(splitPosition k).2‖ ≤ (splitPosition k).1 ∧
      (splitPosition k).1 ≤ e from ⟨hp,he⟩)]
    cases l using Fin.cases
    · rw [component_zero]
      rfl
    · rw [component_succ]
      rfl
  fin_cases i <;> fin_cases j <;> simp [pauliSymbol,pauliEntry,h,momentumPair_apply,
    spinSymbol,spinUnit,Pi.single_apply]

variable (C : MultipletChart Z F) (D : SpectralCoordinates J μ Y C.vacuumScope)

theorem MultipletChart.vacuum_derivative {e : ℝ} (he : 0 ≤ e) (i j : Fin 2) (v : V) :
    C.vacuumVector e (F.deriv i j v) =
      Complex.I • J.pauli e i j (C.vacuumVector e v) := by
  change C.full _ e Z.fields.vacuum = _
  rw [C.full_deriv he,translationAction,LinearMap.smul_apply,gradedAction_even,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    J.pauli_ground Z.ground,map_zero,sub_zero]
  rfl

theorem MultipletChart.component_amplitude (i j : Fin 2) (v : V) :
    ∀ᵐ k ∂μ, C.amplitude D k (F.deriv i j v) =
      (Complex.I * momentumPair k (spinUnit i) (spinUnit j)) • C.amplitude D k v := by
  have h := ae_all_iff.mpr (fun n : ℕ => D.multiply _ (J.read_pauli n i j).1
    _ (C.mem_scope (Nat.cast_nonneg n) v))
  have g := ae_all_iff.mpr (fun n : ℕ => D.future _ (C.mem_scope (Nat.cast_nonneg n) v))
  filter_upwards [h,g] with k hk hg
  let n := ⌈k 0⌉₊
  have a := hk n
  rw [(J.read_pauli n i j).2] at a
  change D.eval k (C.vacuumVector n (F.deriv i j v)) =
    _ • D.eval k (C.vacuumVector n v)
  rw [C.vacuum_derivative (Nat.cast_nonneg n),map_smul,a,smul_smul]
  rcases hg n with hp|hz
  · rw [pauli_value k i j hp (Nat.le_ceil _)]
  · rw [hz,smul_zero,smul_zero]

#print axioms XuGap.JointSpectrum.axis_ground
#print axioms XuGap.JointSpectrum.pauli_ground
#print axioms XuGap.pauli_value
#print axioms XuGap.MultipletChart.vacuum_derivative
#print axioms XuGap.MultipletChart.component_amplitude

end XuGap
