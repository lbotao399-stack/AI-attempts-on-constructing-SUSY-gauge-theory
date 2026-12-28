import XuGap.FiniteReading

/-!
# A finite spectral resolution on the algebraic union

At each finite step the omitted positive measure is exactly the
vector measure of the residual. On a generator or a finite linear
combination of its bounded multipliers this residual eventually vanishes.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {J : JointSpectrum H} {u : ℕ → H}
    {μ : Measure Momentum}
variable (D : CyclicFrame J u μ)

theorem CyclicFrame.window_square (n : ℕ) (x : H) (k : Momentum) :
    ‖D.window (n+1) x k‖^2 = ‖D.value n x k‖^2 + ‖D.window n x k‖^2 := by
  have a : ⟪fiberUnit n (D.value n x k), D.window n x k⟫_ℂ = 0 := by
    rw [fiberUnit,lp.singleContinuousLinearMap_apply,lp.inner_single_left,D.window_entry]
    simp
  have t : ‖fiberUnit n (D.value n x k)‖ = ‖D.value n x k‖ :=
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2) _ _
  rw [show D.window (n+1) x k = fiberUnit n (D.value n x k) + D.window n x k by
    simp only [window,Finset.sum_range_succ,add_comm]]
  simp only [pow_two,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ a,t]

theorem power_density_sum {f g : Momentum → ℝ} (hf : Measurable f)
    (h : ∀ k, 0 ≤ f k) (q : ∀ k, 0 ≤ g k) :
    spectralDensity μ (fun k => f k + g k) = spectralDensity μ f + spectralDensity μ g := by
  unfold spectralDensity
  rw [← withDensity_add_left hf.ennreal_ofReal]
  congr 1
  funext k
  exact ENNReal.ofReal_add (h k) (q k)

variable [IsFiniteMeasure μ]

theorem CyclicFrame.telescope (n : ℕ) (x : H) :
    J.vectorMeasure x = J.vectorMeasure (J.remainder u n x) +
      spectralDensity μ (fun k => ‖D.window n x k‖^2) := by
  induction n with
  | zero =>
    simp [JointSpectrum.remainder,window,spectralDensity]
  | succ n ih =>
    simp_rw [D.window_square]
    rw [power_density_sum ((D.meas n x).norm.pow_const 2)
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _),← add_assoc,← D.density]
    exact ih

theorem CyclicFrame.readout_density {x : H} (hx : x ∈ J.finitePart u) :
    J.vectorMeasure x = spectralDensity μ (fun k => ‖D.readout k x‖^2) := by
  obtain ⟨n,h⟩ := hx
  have a : J.vectorMeasure 0 = 0 := by
    ext s hs
    simp [J.setMeasure hs]
  have g := D.telescope n x
  rw [h,a,zero_add] at g
  simp_rw [D.readout_eq h]
  exact g

def CyclicFrame.coordinates {M : Set H} (h : M ⊆ J.finitePart u) :
    SpectralCoordinates J μ SpectralFiber M where
  eval := D.readout
  meas _ hx := D.readout_meas (h hx)
  norm _ hx := D.readout_density (h hx)
  multiply _ hf x _ := D.readout_multiply x hf

theorem JointSpectrum.local_coordinates (J : JointSpectrum H) (u : ℕ → H)
    {M : Set H} (h : M ⊆ J.finitePart u) :
    ∃ μ, IsFiniteMeasure μ ∧ Nonempty (SpectralCoordinates J μ SpectralFiber M) := by
  obtain ⟨ν,hν,⟨a⟩⟩ := J.cyclic_frame u
  letI := hν
  exact ⟨ν,hν,⟨a.coordinates h⟩⟩

#print axioms XuGap.CyclicFrame.window_square
#print axioms XuGap.power_density_sum
#print axioms XuGap.CyclicFrame.telescope
#print axioms XuGap.CyclicFrame.readout_density
#print axioms XuGap.JointSpectrum.local_coordinates

end XuGap
