import PhysicalSector.ScaleJets

/-! Polynomial coefficients of a jet in the original exterior algebra.
Use the full potential in the derivative at nonzero amplitude. -/
noncomputable section
open LatticeGap LatticeDag.Symmetry Polynomial
open scoped ContDiff
namespace PhysicalSector

def stripped (Φ : Smooth) (t : ℝ) : Factor → Smooth.Grassmann Φ.size
  | (.curv ds μ ν, a) => algebraMap ℂ _
      ((scaleField Φ t).covs ds (curlJet Φ μ ν t) 0 a)
  | (.gluino ds α, a) => ExteriorAlgebra.ι ℂ fun k =>
      (scaleField Φ t).covs ds (Φ.ψ k α) 0 a

theorem split_factor (Φ : Smooth) (t : ℝ) (b : Factor) :
    (scaleField Φ t).factor b = (t:ℂ) • stripped Φ t b := by
  rcases b with ⟨⟨ds,μ,ν⟩|⟨ds,α⟩,a⟩
  · rw [Smooth.factor, scaleField_curvature,
      covs_smul _ _ ((curlJet_poly Φ μ ν).smooth t), stripped]
    change algebraMap ℂ (Smooth.Grassmann Φ.size)
      ((t : ℂ) * ((scaleField Φ t).covs ds (curlJet Φ μ ν t) 0 a)) = _
    rw [map_mul, Algebra.smul_def]
  · rw [Smooth.factor, stripped, ← map_smul]
    congr 1
    funext k
    exact congrArg (fun z : R4 → Fin 3 → ℂ => z 0 a)
      (covs_smul (scaleField Φ t) (t:ℂ) (Φ.ψ_smooth k α) ds)

theorem scalar_map {R : Type} [Ring R] [Algebra ℂ R] (p : Polynomial ℂ) (t : ℝ) :
    scalarAt R t (p.map (algebraMap ℂ R)) = algebraMap ℂ R (scalarAt ℂ t p) := by
  change eval (algebraMap ℂ R t) _ = algebraMap ℂ R (eval (t:ℂ) p)
  rw [eval_map, eval₂_at_apply]

theorem finite_odd {n : ℕ} (v : Fin n → ℂ) :
    ExteriorAlgebra.ι ℂ v =
      ∑ k : Fin n, v k • ExteriorAlgebra.ι ℂ (Pi.single k (1 : ℂ) : Fin n → ℂ) := by
  rw [show v = ∑ k, v k • (Pi.single k (1 : ℂ) : Fin n → ℂ) from by
    ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
  simp [map_smul, Finset.sum_apply, Pi.single_apply]

theorem jet_polynomial (Φ : Smooth) (b : Factor) :
    ∃ p : Polynomial (Smooth.Grassmann Φ.size), ∀ t : ℝ,
      scalarAt _ t p = stripped Φ t b := by
  rcases b with ⟨⟨ds,μ,ν⟩|⟨ds,α⟩,a⟩
  · obtain ⟨p,hp⟩ := ((curlJet_poly Φ μ ν).covariant Φ ds).coordinate 0 a
    exact ⟨p.map (algebraMap ℂ _), fun t => by rw [scalar_map, hp]; rfl⟩
  · choose p hp using fun k =>
      ((JetPolynomial.fixed (Φ.ψ_smooth k α)).covariant Φ ds).coordinate 0 a
    refine ⟨∑ k, (p k).map (algebraMap ℂ _) *
      C (ExteriorAlgebra.ι ℂ (Pi.single k (1 : ℂ) : Fin Φ.size → ℂ)), fun t => ?_⟩
    rw [stripped, finite_odd, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, scalarAt_C, scalar_map, hp, Algebra.smul_def]

def wordPolynomial (Φ : Smooth) : Raw →ₐ[ℂ] Polynomial (Smooth.Grassmann Φ.size) :=
  FreeAlgebra.lift ℂ fun b => (jet_polynomial Φ b).choose

theorem wordPolynomial_eval (Φ : Smooth) (t : ℝ) :
    (scalarAt _ t).comp (wordPolynomial Φ) = FreeAlgebra.lift ℂ (stripped Φ t) := by
  ext b
  simp only [wordPolynomial, Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
  exact (jet_polynomial Φ b).choose_spec t

#print axioms PhysicalSector.stripped
#print axioms PhysicalSector.split_factor
#print axioms PhysicalSector.scalar_map
#print axioms PhysicalSector.finite_odd
#print axioms PhysicalSector.jet_polynomial
#print axioms PhysicalSector.wordPolynomial
#print axioms PhysicalSector.wordPolynomial_eval
end PhysicalSector
