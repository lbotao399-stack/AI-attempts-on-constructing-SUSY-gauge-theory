import JetMaxwell

/-!
# Directional derivatives of the homogeneous wave profiles
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open Complex
abbrev Direction := Fin 4 → ℂ
abbrev Colour := Fin 3 → ℂ

def phase (q : Direction) : R4 →L[ℝ] ℂ :=
  ∑ i : Fin 4, q i • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))

theorem phase_value (q : Direction) (x : R4) :
    phase q x = ∑ i, q i * (x i : ℂ) := by
  simp [phase,ContinuousLinearMap.sum_apply]

theorem partial_phase (q : Direction) (μ : Fin 4) (x : R4) :
    partialD μ (phase q) x = q μ := by
  rw [partialD,(phase q).fderiv,phase_value]
  simp [Pi.single_apply,apply_ite Complex.ofReal]

theorem partial_product (μ : Fin 4) (f g : R4 → ℂ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : R4) :
    partialD μ (fun y => f y * g y) x = f x * partialD μ g x + g x * partialD μ f x := by
  unfold partialD
  rw [fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem partial_power (q : Direction) (μ : Fin 4) (r : ℕ) (x : R4) :
    partialD μ (fun y => (phase q y)^r) x = r * (phase q x)^(r-1) * q μ := by
  induction r with
  | zero =>
    simp only [pow_zero,partialD,fderiv_const_apply,ContinuousLinearMap.zero_apply,Nat.cast_zero,zero_mul]
  | succ r ih =>
    simp only [pow_succ (phase q _) r]
    rw [partial_product μ (fun y => (phase q y)^r) (phase q)
      ((phase q).contDiff.pow r) (phase q).contDiff,partial_phase,ih]
    cases r
    · simp
    · simp only [Nat.add_sub_cancel,Nat.succ_sub_one,pow_succ,Nat.cast_succ]
      ring

def mono (q : Direction) (r : ℕ) (v : Colour) : VectorField :=
  fun x => (phase q x)^r • v

theorem smooth_mono (q : Direction) (r : ℕ) (v : Colour) : ContDiff ℝ ∞ (mono q r v) := by
  rw [contDiff_pi]
  intro i
  exact ((phase q).contDiff.pow r).mul contDiff_const

theorem partial_value (μ : Fin 4) (f : R4 → ℂ) (hf : ContDiff ℝ ∞ f) (v : Colour) (x : R4) :
    partialD μ (fun y => f y • v) x = partialD μ f x • v := by
  unfold partialD
  rw [fderiv_smul_const (hf.differentiable (by simp) x)]
  rfl

theorem partial_mono (q : Direction) (r : ℕ) (v : Colour) (μ : Fin 4) :
    partialD μ (mono q r v) = ((r : ℂ) * q μ) • mono q (r-1) v := by
  funext x
  unfold mono
  rw [partial_value μ _ ((phase q).contDiff.pow r),partial_power]
  simp only [Pi.smul_apply,smul_smul]
  rw [mul_right_comm]

#print axioms LinearJets.Direction
#print axioms LinearJets.Colour
#print axioms LinearJets.phase
#print axioms LinearJets.phase_value
#print axioms LinearJets.partial_phase
#print axioms LinearJets.partial_product
#print axioms LinearJets.partial_power
#print axioms LinearJets.mono
#print axioms LinearJets.smooth_mono
#print axioms LinearJets.partial_value
#print axioms LinearJets.partial_mono
end LinearJets
