import VacuumTests.Calculus
import VacuumTests.RealEdge
import XuGap.Transport

/-! A matrix element of any positive-frequency group vanishes identically if it vanishes on a neighborhood of zero. The vectors need no smoothness. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}

omit [CompleteSpace H] in
theorem scalar_line (S : JointSpectrum H) (u v : H)
    {r : FourMomentum → ℝ} (hm : Measurable r) (hr : ∀ p, 0 ≤ r p)
    (h : ∀ᶠ t : ℝ in 𝓝 0, ⟪u,S.read (fun p => wave (r p) t) v⟫_ℂ = 0)
    (t : ℝ) : ⟪u,S.read (fun p => wave (r p) t) v⟫_ℂ = 0 := by
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp h
  let f := fun w : ℂ => S.read (fun p => primitive (r p) w) v
  let g := fun w : ℂ => S.read (fun p => wave (r p) w) v
  refine edge_recovery (f := (innerSL ℂ u) ∘ f) (g := (innerSL ℂ u) ∘ g) hδ
    (fun z hz => (innerSL ℂ u).hasFDerivAt.comp_hasDerivWithinAt _ (spectral_deriv hm hr S v hz))
    (fun y hy => hb ?_) t
  simpa only [dist_zero_right,Real.norm_eq_abs] using hy

def forward (d : Momentum) : Prop := ‖(splitPosition d).2‖ ≤ (splitPosition d).1

def frequency (d : Momentum) (p : FourMomentum) : ℝ :=
  max 0 ((splitPosition d).1 * p.1 + ⟪(splitPosition d).2,p.2⟫_ℝ)

theorem frequency_measurable (d : Momentum) : Measurable (frequency d) := by
  apply Continuous.measurable
  unfold frequency
  fun_prop

theorem wave_agrees {d : Momentum} (hd : forward d) (t : ℝ) (p : FourMomentum)
    (hp : ‖p.2‖ ≤ p.1) :
    wave (frequency d p) t = translationWave (splitPosition (t • d)) p := by
  let x := splitPosition d
  have h : 0 ≤ x.1 * p.1 + ⟪x.2,p.2⟫_ℝ := by
    have hb : |⟪x.2,p.2⟫_ℝ| ≤ x.1 * p.1 :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hd hp (norm_nonneg _) ((norm_nonneg _).trans hd))
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp hb).1
  have he : splitPosition (t • d) = t • x := rfl
  unfold frequency wave translationWave timePhase
  rw [max_eq_right h,he,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_left]
  dsimp [x]
  push_cast
  congr 1
  ring

omit [CompleteSpace H] in
theorem positive_line (S : JointSpectrum H) (u v : H) {d : Momentum} (hd : forward d)
    (h : ∀ᶠ t : ℝ in 𝓝 0, ⟪u,S.move (t • d) v⟫_ℂ = 0)
    (t : ℝ) : ⟪u,S.move (t • d) v⟫_ℂ = 0 := by
  have hn (p) : 0 ≤ frequency d p := le_max_left _ _
  have law (s : ℝ) : S.read (fun p => wave (frequency d p) s) = S.move (s • d) :=
    S.congr (wave_symbol (frequency_measurable d) hn (by simp [upperEdge]))
      (translationWave_bounded _) (wave_agrees hd s)
  rw [← law]
  apply scalar_line S u v (frequency_measurable d) hn
  simpa only [law] using h

#print axioms XuGap.VacuumTests.scalar_line
#print axioms XuGap.VacuumTests.forward
#print axioms XuGap.VacuumTests.frequency
#print axioms XuGap.VacuumTests.frequency_measurable
#print axioms XuGap.VacuumTests.wave_agrees
#print axioms XuGap.VacuumTests.positive_line

end XuGap.VacuumTests
