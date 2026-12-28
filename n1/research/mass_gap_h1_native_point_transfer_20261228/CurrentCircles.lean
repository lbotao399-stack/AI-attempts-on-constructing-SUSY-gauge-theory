import D4Bridge.PairedFifth
import D4Bridge.PairedRoot
import D4Bridge.PairReading
import D4Bridge.MeasuredCircles

/-! Apply the two measured stress identities on each countable restriction. The auxiliary closure map can be zero. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000



open scoped ComplexConjugate
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} {v : ℂ} {y : Momentum}

variable [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (C : MultipletChart Z F)
    (B : SpinKinematics Z.action) (hb : C.axialCovariance B)

variable (hv : v ≠ 0)
    (A : CapLift Z.action) (k : C.realTests)
    (c : PhysicalCircles C v)

variable {κ : ℝ} (hk : κ ≠ 0)
    (w : WardLocality Z.fields)


include hb hv A k c hk w in
theorem gap_of_current_circles (stress : StressSystem Z.fields (stressLabel C κ)) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ q ∈ jointSupport J.μ, q = 0 ∨ e^2 ≤ q.1^2 - ‖q.2‖^2 := by
  obtain ⟨d,d'⟩ := c.both A k (S:=1)
  obtain ⟨r,r'⟩ := profile_pair A k
    (fun y hy he => refined_profile (fine_of_ward w) (Classical.choice (c y hy he)))
  let U := fzStress F κ
  let i := stressLabel C κ
  have hp : StressPair F U κ := current_stress_pair F hk
  have q : Z.smallTensor i := small_of_pair C B hb hv d d' hp (.inl rfl) i
    (stress_matching C κ) w r r'
  apply gap_of_measured_split i stress (current_real k κ) q
    (by norm_num : (0:ℝ) < 1/8) (by norm_num)
  obtain ⟨P⟩ := F.small_core U 0
  have hr : ∀ y : Momentum, ‖y‖ = 1 → y 0 = 0 →
      Z.shell.RootedGradient 1 (C.wordChart P).primary v y := by
    rw [C.word_primary]
    exact d
  have hl' : ∀ y : Momentum, ‖y‖ = 1 → y 0 = 0 →
      Z.shell.reflect.RootedGradient 1 (C.wordChart P).secondary (conj v * Complex.I) y := by
    rw [C.word_secondary]
    exact d'
  choose R hn _ _ t using component_of_pair (C.wordChart P) hv hr hl'
    (restrict_pair P hp) (.inl rfl) B (C.word_covariance P hb) i
    (C.word_test P i (stress_matching C κ)) P.small
  refine Z.split_of_tail i Z.shell_agrees (C := ∑ p, R p) ?_
  intro p E he hu n
  refine (t p E he hu n).trans ?_
  have g : R p ≤ ∑ j, R j :=
    Finset.single_le_sum (f := R) (fun j _ => hn j) (Finset.mem_univ _)
  gcongr

#print axioms XuGap.NativeSchwartz.gap_of_current_circles
end XuGap.NativeSchwartz
