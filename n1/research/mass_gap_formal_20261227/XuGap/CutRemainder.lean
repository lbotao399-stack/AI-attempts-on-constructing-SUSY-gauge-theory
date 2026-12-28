import XuGap.UniformDamping

/-!
# The weighted error tested only on integer energy windows

Use a single order and a common decay estimate over all windows
on a fixed ray. The residual on the full Hilbert space is an
output of this construction.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {c : ℝ} {m n : ℕ} {s v : V}
variable {C} {M : ℝ → ℝ → H →L[ℂ] H} {K : ℝ → V} {δ b t : ℝ}

def MultipletChart.residual (C : MultipletChart Z F) (M : ℝ → ℝ → H →L[ℂ] H)
    (K : ℝ → V) (t : ℝ) : ℝ → H →L[ℂ] H :=
  (fun c => M c (-t)) - C.full (K t)

def CutRemainder (C : MultipletChart Z F) (M : ℝ → ℝ → H →L[ℂ] H) (K : ℝ → V) :=
  ∃ (m : ℕ) (b δ : ℝ), 0 < δ ∧ ∀ᶠ t in atTop,
    ∀ n, ‖J.dampedCut m (C.residual M K t) n‖ ≤ b * Real.exp (-δ*t)

variable (a : AnnularCuts J M) (h : CutRemainder C M K)

include a in
theorem AnnularCuts.residual (ht : 0 ≤ t) :
    CoherentSlice J physicalUnit (C.residual M K t) := by
  obtain ⟨m,b,k⟩ := a.bounds t ht
  intro c d h₁ h₂
  simp only [MultipletChart.residual,Pi.sub_apply,compressed,mul_sub,sub_mul]
  exact congrArg₂ (· - ·) ((k t ⟨ht,le_rfl⟩).1 h₁ h₂) (C.full_coherent (K t) h₁ h₂)

include a in
theorem AnnularCuts.uniform_test (ht : 0 ≤ t)
    (e : ∀ n, ‖J.dampedCut m (C.residual M K t) n‖ ≤ b) :
    ∃ D : H →L[ℂ] H, ‖D‖ ≤ b ∧ ∀ c, 0 < c →
      M c (-t) = C.full (K t) c + J.restore m D c := by
  obtain ⟨D,u,v⟩ := (CoherentSlice.kernel_iff (a.residual ht)).mp e
  refine ⟨D,u,fun c hc => ?_⟩
  rw [v _ hc,MultipletChart.residual,Pi.sub_apply]
  abel

include a h in
theorem CutRemainder.witness :
    ∃ (m : ℕ) (R : ℝ → H →L[ℂ] H) (b δ : ℝ), 0 < δ ∧
    ∀ᶠ t in atTop, ‖R t‖ ≤ b * Real.exp (-δ*t) ∧ ∀ c, 0 < c →
      M c (-t) = C.full (K t) c + J.restore m (R t) c := by
  obtain ⟨m,b,δ,hd,w⟩ := h
  obtain ⟨t₀,hw⟩ := eventually_atTop.mp (w.and (eventually_ge_atTop 0))
  have e (t : ℝ) (ht : t₀ ≤ t) := a.uniform_test (hw _ ht).2 (hw _ ht).1
  choose! R hr he using e
  exact ⟨m,R,b,δ,hd,(eventually_ge_atTop t₀).mono fun t ht => ⟨hr t ht,he t ht⟩⟩

#print axioms XuGap.AnnularCuts.residual
#print axioms XuGap.AnnularCuts.uniform_test
#print axioms XuGap.CutRemainder.witness

end XuGap
