import ConeCovariance

open Set MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate Topology
namespace DotD12Polar
variable {H E : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Polarization of the actual translation matrix coefficient, for
a bounded operator not assumed selfadjoint. The four diagonal reads
are of u+v, u-v, u-iv, u+iv. -/
theorem coefficient_polarization (T : H →L[ℂ] H) (u v : H) :
    (⟪u+v,T (u+v)⟫_ℂ - ⟪u-v,T (u-v)⟫_ℂ) +
    I * (⟪u-I • v,T (u-I • v)⟫_ℂ - ⟪u+I • v,T (u+I • v)⟫_ℂ)
      = 4 * ⟪u,T v⟫_ℂ := by
  simp only [map_add,map_sub,map_smul,inner_add_left,inner_sub_left,inner_add_right,
    inner_sub_right,inner_smul_left,inner_smul_right,conj_I]
  ring_nf
  simp [show I ^ 2 = -1 by rw [pow_two,I_mul_I]]
  ring

/-- Actual positive diagonal spectral measures give the exact complex
matrix coefficient using polarization, without postulating Jordan parts. -/
theorem matrix_spectral_read (U : E → H →L[ℂ] H) (μ : H → Measure E)
    (hdiag : ∀ x v, charFun (μ v) x = ⟪v,U x v⟫_ℂ) (u v : H) (x : E) :
    DotD12Cone.complexRead (μ (u+v)) (μ (u-v)) (μ (u-I • v)) (μ (u+I • v)) x =
      4 * ⟪u,U x v⟫_ℂ := by
  simp only [DotD12Cone.complexRead,hdiag]
  exact coefficient_polarization (U x) u v

/-- The reflected positive spectral measure has the reverse Fourier
character; this is an actual measure map, not a new assumed read. -/
theorem reflected_charFun (μ : Measure E) (x : E) :
    charFun (μ.map fun p => -p) x = charFun μ (-x) := by
  simpa only [neg_one_smul] using (charFun_map_smul (μ := μ) (-1) x)

/-- Reflection transports concentration on the forward cone to
concentration on its negative using the original measure. -/
theorem reflected_support (μ : Measure E) (C D : Set E)
    (hmC : MeasurableSet C) (hD : MeasurableSet D) (hC : μ.restrict C = μ)
    (href : ∀ p ∈ C, -p ∈ D) :
    (μ.map fun p => -p).restrict D = μ.map fun p => -p := by
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff (μ := μ) (f := fun p : E => -p) (p := fun x => x ∈ D) measurable_neg.aemeasurable hD).mpr
  have hmem : ∀ᵐ p ∂μ, p ∈ C := by
    rw [← hC]
    exact ae_restrict_mem hmC
  exact hmem.mono href

/-- If U(-x) is adjoint to U(x), its reversed coefficient is
represented by four reflected positive spectral measures. -/
theorem backward_spectral_read (U : E → H →L[ℂ] H) (μ : H → Measure E)
    (hdiag : ∀ x v, charFun (μ v) x = ⟪v,U x v⟫_ℂ)
    (hU : ∀ x, U (-x) = (U x).adjoint) (u v : H) (x : E) :
    DotD12Cone.complexRead
      ((μ (u+v)).map fun p => -p) ((μ (u-v)).map fun p => -p)
      ((μ (u-I • v)).map fun p => -p) ((μ (u+I • v)).map fun p => -p) x =
      4 * ⟪u,(U x).adjoint v⟫_ℂ := by
  simp only [DotD12Cone.complexRead,reflected_charFun,hdiag,← hU]
  exact coefficient_polarization (U (-x)) u v

end DotD12Polar
#print axioms DotD12Polar.coefficient_polarization
#print axioms DotD12Polar.matrix_spectral_read
#print axioms DotD12Polar.reflected_charFun
#print axioms DotD12Polar.reflected_support
#print axioms DotD12Polar.backward_spectral_read

namespace DotD12Polar
variable {H E W : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Opposing coefficients obtained from the same positive diagonal
spectral family are constant. In particular the eight complex-Jordan
read premises of #1877 are replaced by four actual diagonal reads on
each side, with the backward family constructed by measure reflection. -/
theorem opposing_coefficients_constant
    (U : E → H →L[ℂ] H) (μ : H → Measure E)
    (hf : ∀ v, IsFiniteMeasure (μ v)) (hdiag : ∀ x v, charFun (μ v) x = ⟪v,U x v⟫_ℂ)
    (hU : ∀ x, U (-x) = (U x).adjoint)
    (C D : Set E) (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hs : ∀ v, (μ v).restrict C = μ v)
    (href : ∀ p ∈ C, -p ∈ D) (hCD : C ∩ D ⊆ {0})
    (u v a b : H)
    (heq : ∀ x, ⟪u,U x v⟫_ℂ = ⟪a,(U x).adjoint b⟫_ℂ) :
    ∀ x, ⟪u,U x v⟫_ℂ = ⟪u,U 0 v⟫_ℂ := by
  letI := hf (u+v)
  letI := hf (u-v)
  letI := hf (u-I • v)
  letI := hf (u+I • v)
  letI := hf (a+b)
  letI := hf (a-b)
  letI := hf (a-I • b)
  letI := hf (a+I • b)
  letI := (μ (a+b)).isFiniteMeasure_map (fun p => -p)
  letI := (μ (a-b)).isFiniteMeasure_map (fun p => -p)
  letI := (μ (a-I • b)).isFiniteMeasure_map (fun p => -p)
  letI := (μ (a+I • b)).isFiniteMeasure_map (fun p => -p)
  have hh := DotD12Cone.opposing_support_constant
    (μ (u+v)) (μ (u-v)) (μ (u-I • v)) (μ (u+I • v))
    ((μ (a+b)).map fun p => -p) ((μ (a-b)).map fun p => -p)
    ((μ (a-I • b)).map fun p => -p) ((μ (a+I • b)).map fun p => -p)
    C D hC hD (hs _) (hs _) (hs _) (hs _)
    (reflected_support _ C D hC hD (hs _) href)
    (reflected_support _ C D hC hD (hs _) href)
    (reflected_support _ C D hC hD (hs _) href)
    (reflected_support _ C D hC hD (hs _) href) hCD
    (fun x => by rw [matrix_spectral_read U μ hdiag,backward_spectral_read U μ hdiag hU,heq])
  intro x
  have ht := hh x
  rw [matrix_spectral_read U μ hdiag,matrix_spectral_read U μ hdiag] at ht
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) ht

/-- On the original weak commutant word roster the actual finite
positive vector spectral measures suffice for both vacuum invariances.
Only the positive family and its physical cone concentration are
supplied; the off-diagonal and backward reads are constructed. -/
theorem both_vacuum_from_diagonal
    (eval : W → H) (dual : W → W) (one : W) (hd : DenseRange eval)
    (hinv : Function.Involutive dual)
    (U : E → H →L[ℂ] H) (T : H →L[ℂ] H) (μ : H → Measure E)
    (hf : ∀ v, IsFiniteMeasure (μ v))
    (hdiag : ∀ x v, charFun (μ v) x = ⟪v,U x v⟫_ℂ)
    (hU : ∀ x, U (-x) = (U x).adjoint) (h0 : U 0 = 1)
    (C D : Set E) (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hs : ∀ v, (μ v).restrict C = μ v)
    (href : ∀ p ∈ C, -p ∈ D) (hCD : C ∩ D ⊆ {0})
    (hread : ∀ x a, ⟪T.adjoint (eval one), U x (eval a)⟫_ℂ =
      ⟪eval (dual a), (U x).adjoint (T (eval one))⟫_ℂ) :
    (∀ x, (U x).adjoint (T.adjoint (eval one)) = T.adjoint (eval one)) ∧
    (∀ x, (U x).adjoint (T (eval one)) = T (eval one)) := by
  apply DotD12Covariance.both_vacuum_invariant eval dual one U T hd hinv hread 0 h0
  intro x a
  have hh := opposing_coefficients_constant U μ hf hdiag hU C D hC hD hs href hCD
    (T.adjoint (eval one)) (eval a) (eval (dual a)) (T (eval one)) (fun x => hread x a) x
  rwa [h0] at hh

end DotD12Polar
#print axioms DotD12Polar.opposing_coefficients_constant
#print axioms DotD12Polar.both_vacuum_from_diagonal
