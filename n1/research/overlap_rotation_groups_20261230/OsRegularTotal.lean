import OsConvolution

/-!
# The smooth orbit domain is dense by compactly supported scalar testing
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open scoped ContDiff
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {V : ℝ → H ≃ₗᵢ[ℂ] H} {f : ℝ → ℂ}

theorem average_orthogonal (p : Line V) {v : H} (a : v ∈ (regularVectors V)ᗮ)
    (b : ContDiff ℝ ∞ f) (d : HasCompactSupport f) :
    (∫ s : ℝ, f s * ⟪v,V s v⟫_ℂ) = 0 := by
  have y := (innerSL ℂ v).integral_comp_comm (average_integrable p b.continuous d v)
  have z := Submodule.inner_left_of_mem_orthogonal (average_regular p b d v) a
  refine Eq.trans ?_ (y.trans z)
  apply integral_congr_ae
  refine Eventually.of_forall ?_
  intro s
  change f s * ⟪v,V s v⟫_ℂ = ⟪v,f s • V s v⟫_ℂ
  rw [inner_smul_right]

theorem regular_total (p : Line V) : Dense ((regularVectors V) : Set H) := by
  have e : (regularVectors V)ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro v a
    have c : Continuous (fun t => ⟪v,V t v⟫_ℂ) := continuous_const.inner (p.strong v)
    have m : ∀ᵐ t : ℝ, ⟪v,V t v⟫_ℂ = 0 := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero c.locallyIntegrable
      intro g i d
      have y := average_orthogonal p a (Complex.ofRealCLM.contDiff.comp i)
        (d.comp_left (g := ((↑) : ℝ → ℂ)) (by simp))
      refine Eq.trans ?_ y
      apply integral_congr_ae
      exact Eventually.of_forall fun t => (Complex.coe_smul (g t) _).symm
    have h := (c.ae_eq_iff_eq (volume : Measure ℝ) continuous_const).mp m
    have z : ⟪v,V 0 v⟫_ℂ = 0 := congrFun h 0
    rw [p.zero] at z
    exact inner_self_eq_zero.mp z
  have b := Submodule.topologicalClosure_eq_top_iff.mpr e
  rw [dense_iff_closure_eq]
  change ((regularVectors V).topologicalClosure : Set H) = univ
  rw [b]
  rfl

#print axioms OsReflection.average_orthogonal
#print axioms OsReflection.regular_total
end OsReflection
