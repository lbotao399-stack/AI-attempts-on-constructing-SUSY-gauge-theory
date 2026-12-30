import VacuumStress.Exact

/-! A single buffered reading can see each fixed low-energy projection. Its inverse is only needed separately on bounded bands. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumStress

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointSpectrum H}

def resolves (J : JointSpectrum H) (D : ℕ → H →L[ℂ] H) : Prop :=
  ∀ m : ℕ, ∃ A : H →L[ℂ] H, ∀ᶠ n in atTop, A * D n = J.cut m

theorem identity_resolves (J : JointSpectrum H) : resolves J (fun _ => 1) :=
  fun m => ⟨J.cut m,Eventually.of_forall fun _ => mul_one _⟩

theorem expanding_resolves (J : JointSpectrum H) {e : ℕ → ℝ} (he : Tendsto e atTop atTop) :
    resolves J (fun n => J.cut (e n)) := by
  intro m
  refine ⟨J.cut m,?_⟩
  filter_upwards [he.eventually (eventually_ge_atTop (m:ℝ))] with n hn
  exact J.nested hn

theorem buffer_left (J : JointSpectrum H) (m : ℕ) :
    J.read (undoBuffer m) * J.buffer = J.cut m := by
  rw [← J.buffer_undo,JointSpectrum.buffer,← J.mul (undoBuffer_bounded _) bufferSymbol_bounded,
    ← J.mul bufferSymbol_bounded (undoBuffer_bounded _)]
  congr 1
  funext p
  exact mul_comm _ _

theorem buffer_resolves (J : JointSpectrum H) : resolves J (fun _ => J.buffer) :=
  fun m => ⟨_,Eventually.of_forall fun _ => buffer_left J m⟩

theorem through_cut {D : ℕ → H →L[ℂ] H} (hd : resolves J D)
    {v : ℕ → H} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (h : Tendsto (fun l => D (n l) (v l)) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun l => J.cut m (v l)) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := hd m
  have t := (A.continuous.tendsto _).comp h
  rw [map_zero] at t
  refine t.congr' ?_
  filter_upwards [hn.eventually hA] with l hl
  exact DFunLike.congr_fun hl (v l)

#print axioms XuGap.VacuumStress.resolves
#print axioms XuGap.VacuumStress.identity_resolves
#print axioms XuGap.VacuumStress.expanding_resolves
#print axioms XuGap.VacuumStress.buffer_left
#print axioms XuGap.VacuumStress.buffer_resolves
#print axioms XuGap.VacuumStress.through_cut

end XuGap.VacuumStress
