import Step08ActualStrengthReflection
namespace Paper
open Matrix Complex
noncomputable section
variable {N : ℕ+}

theorem actual_faceColor_one (a : Fin 3) : su2FaceColor a 1=0 := by
  unfold su2FaceColor
  change trace (pauli a*1)/(2*I)=0
  rw [mul_one]
  fin_cases a <;> simp [pauli,trace_fin_two]

theorem actual_fieldStrength_diagonal_zero (U : GaugeField (N*2)) (x : Lattice N)
    (i : Fin 4) (a : Fin 3) : fieldStrength U x i i a=0 := by
  have h : plaquette U (fineSite x) i i=1 := by simp [plaquette]
  change su2FaceColor a (plaquette U (fineSite x) i i)=0
  rw [h,actual_faceColor_one]

theorem actual_reflectedStencil_diagonal_zero (μ i : Fin 4) (U : GaugeField (N*2))
    (x : Lattice N) (a : Fin 3) : reflectedStencilRead μ i i U x a=0 := by
  unfold reflectedStencilRead
  split_ifs
  · dsimp only
    have h : plaquette U (fineSite x-unitStep μ) i i=1 := by simp [plaquette]
    rw [h,mul_one,mul_inv_cancel,actual_faceColor_one]
  · exact actual_fieldStrength_diagonal_zero U x i a

theorem actual_reflectedStrengthField_diagonal_zero (μ i α : Fin 4)
    (U : GaugeField (N*2)) (x : Lattice N) :
    reflectedStrengthField μ i i α U x=0 := by
  simp [reflectedStrengthField,actual_reflectedStencil_diagonal_zero]

/-- Full actual finite local source after a linear reflection. For strengths
this is explicitly the signed stencil, not the unmodified forward read. -/
def reflectionFieldRead (cut : Lattice N) (μ : Fin 4) (x : Lattice N)
    (U : GaugeField (N*2)) : Field → Grassmann N
  | .bilinear u => latticeField (reflectSite cut μ x) U (.bilinear (!u))
  | .strength ρ σ α =>
    (if ρ=μ ∨ σ=μ then (-1:ℂ) else 1) •
      (∑ β, reflectionSpin μ α β • reflectedStrengthField μ ρ σ β U (reflectSite cut μ x))

/-- Literal all labels, including repeated-axis zero strengths. -/
theorem actual_reflectionFieldRead (cut : Lattice N) (μ : Fin 4) (x : Lattice N)
    (U : GaugeField (N*2)) (l : Field) :
    subst (reflectionSourceFrame cut μ) (latticeField x (doubledReflectGauge cut μ U) l)=
      reflectionFieldRead cut μ x U l := by
  cases l with
  | bilinear u =>
    exact actual_latticeField_bilinear_reflection cut μ x u (doubledReflectGauge cut μ U) U
  | strength ρ σ α =>
    by_cases h : ρ=σ
    · subst σ
      simp [latticeField,actual_fieldStrength_diagonal_zero,reflectionFieldRead,
        actual_reflectedStrengthField_diagonal_zero]
    · exact actual_latticeField_strength_reflection cut μ ρ σ α h U x

/-- Same ordered word; no field-order permutation or parity shortcut. -/
theorem actual_reflected_word_subst (cut : Lattice N) (μ : Fin 4)
    (U : GaugeField (N*2)) (ls : List (Lattice N × Field)) :
    subst (reflectionSourceFrame cut μ)
      (ls.map (fun p => latticeField p.1 (doubledReflectGauge cut μ U) p.2)).prod =
      (ls.map (fun p => reflectionFieldRead cut μ p.1 U p.2)).prod := by
  induction ls with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,map_mul,
      actual_reflectionFieldRead,ih]

/-- Actual target expectation of every local field word is invariant under
the finite signed-stencil reflection of its complete ordered polynomial. -/
theorem actual_reflected_word_expectation (μ : Fin 4) (β : ℝ)
    {c : SU2 → ℝ} (hc : IsCutoff c) (ls : List (Lattice N × Field)) :
    expectation β c (fun U => (ls.map (fun p => reflectionFieldRead (opposite N) μ p.1 U p.2)).prod)=
      expectation β c (fun U => (ls.map (fun p => latticeField p.1 U p.2)).prod) := by
  have h := actual_expectation_linear_reflection μ β hc
      (fun U => (ls.map (fun p => latticeField p.1 U p.2)).prod)
  have e : (fun U : GaugeField (N*2) => subst (reflectionSourceFrame (opposite N) μ)
      (ls.map (fun p => latticeField p.1 (doubledReflectGauge (opposite N) μ U) p.2)).prod)=
      (fun U => (ls.map (fun p => reflectionFieldRead (opposite N) μ p.1 U p.2)).prod) := by
    funext U
    exact actual_reflected_word_subst (opposite N) μ U ls
  rw [e] at h
  exact h

#print axioms actual_fieldStrength_diagonal_zero
#print axioms actual_reflectionFieldRead
#print axioms actual_reflected_word_subst
#print axioms actual_reflected_word_expectation
end
end Paper
