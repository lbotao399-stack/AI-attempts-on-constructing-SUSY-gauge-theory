import BoxKernel

/-! Exact block-Fubini factorization of the SAME Step16 unit-cube Fourier
coefficients on product tests. No factorization of interacting source
coefficients is assumed; only the mathematical Fourier test transform. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap BigOperators
open MeasureTheory Set Filter Step16Joint Step17Prep.JointDensity.Port
namespace Step17Prep.JointRealization

/-- The exact four-coordinate blocks used by the actual position profiles. -/
def blockEquiv (k : ℕ) (A : Type) : (Fin (4*k)→A) ≃ (Fin k→Fin 4→A) where
  toFun x j := positionBlock x j
  invFun z q := z (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1
  left_inv x := by
    funext q
    change x (finProdFinEquiv (finProdFinEquiv.symm q))=x q
    rw [Equiv.apply_symm_apply]
  right_inv z := by
    funext j μ
    simp [positionBlock]

@[simp] theorem blockEquiv_apply {k : ℕ} {A : Type} (x : Fin (4*k)→A) (j : Fin k) :
    blockEquiv k A x j=positionBlock x j := rfl

/-- Measurable reindexing of coordinates. -/
def blockMeasurable (k : ℕ) : (Fin (4*k)→ℝ) ≃ᵐ (Fin k→Fin 4→ℝ) where
  toEquiv := blockEquiv k ℝ
  measurable_toFun := by
    apply measurable_pi_lambda
    intro j
    apply measurable_pi_lambda
    intro μ
    exact measurable_pi_apply _
  measurable_invFun := by
    apply measurable_pi_lambda
    intro q
    change Measurable (fun z : Fin k→Fin 4→ℝ => z (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1)
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)

private theorem block_rect {k : ℕ} (S : Fin (4*k)→Set ℝ) :
    (blockMeasurable k).symm ⁻¹' (univ.pi S) =
      univ.pi (fun j : Fin k => univ.pi (positionBlock S j)) := by
  ext z
  constructor
  · intro hz j hj μ hμ
    have h := hz (finProdFinEquiv (μ,j)) (mem_univ _)
    change z (finProdFinEquiv.symm (finProdFinEquiv (μ,j))).2 (finProdFinEquiv.symm (finProdFinEquiv (μ,j))).1 ∈ S (finProdFinEquiv (μ,j)) at h
    simpa [positionBlock] using h
  · intro hz q hq
    have h := hz (finProdFinEquiv.symm q).2 (mem_univ _) (finProdFinEquiv.symm q).1 (mem_univ _)
    change z (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1 ∈ S (finProdFinEquiv ((finProdFinEquiv.symm q).1,(finProdFinEquiv.symm q).2)) at h
    change z (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1 ∈ S q
    rw [show finProdFinEquiv ((finProdFinEquiv.symm q).1,(finProdFinEquiv.symm q).2)=q from Equiv.apply_symm_apply _ _] at h
    exact h

/-- Exact unit-cube measure is carried to the product of the 4D block
measures: prove on all coordinate rectangles, using uniqueness of Pi measure. -/
theorem block_measurePreserving (k : ℕ) : MeasurePreserving (blockMeasurable k).symm
    (Measure.pi (fun _ : Fin k => cubeMeasure 4 (origin 4))) (cubeMeasure (4*k) (origin (4*k))) where
  measurable := (blockMeasurable k).symm.measurable
  map_eq := by
    unfold cubeMeasure at *
    refine (MeasureTheory.Measure.pi_eq fun S hs => ?_).symm
    simp only [MeasurableEquiv.map_apply,block_rect,Measure.pi_pi,positionBlock,origin]
    rw [← Equiv.prod_comp (finProdFinEquiv : Fin 4 × Fin k ≃ Fin (4*k))]
    rw [Fintype.prod_prod_type]
    exact Finset.prod_comm

/-- Fourier phase factorizes by position in the same flattening. -/
theorem block_phase {k : ℕ} (n : Fin (4*k)→ℤ) (x : Fin (4*k)→ℝ) :
    cubePhase (4*k) n x = ∏ j,cubePhase 4 (positionBlock n j) (positionBlock x j) := by
  unfold cubePhase positionBlock
  rw [← Equiv.prod_comp (finProdFinEquiv : Fin 4 × Fin k ≃ Fin (4*k))]
  rw [Fintype.prod_prod_type]
  exact Finset.prod_comm

/-- Actual joint Fourier coefficient on a product test is the product of
its one-point Fourier coefficients (a pure test-space identity). -/
theorem cubeCoeff_product {k : ℕ} (n : Fin (4*k)→ℤ) (f : FlatTest (4*k)) (g : Fin k→FlatTest 4)
    (hp : ∀ x, f x=∏ j,g j (positionBlock x j)) :
    cubeCoeff (4*k) (origin (4*k)) n f =
      ∏ j, cubeCoeff 4 (origin 4) (positionBlock n j) (g j) := by
  unfold cubeCoeff
  rw [← (block_measurePreserving k).integral_comp']
  have he (z : Fin k→Fin 4→ℝ) (j : Fin k) : positionBlock ((blockMeasurable k).symm z) j=z j :=
    congrFun ((blockEquiv k ℝ).apply_symm_apply z) j
  have h (z : Fin k→Fin 4→ℝ) :
      cubePhase (4*k) n ((blockMeasurable k).symm z) * f ((blockMeasurable k).symm z) =
        ∏ j,cubePhase 4 (positionBlock n j) (z j) * g j (z j) := by
    rw [block_phase,hp,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    rw [he z j]
  simp_rw [h]
  exact integral_fintype_prod_eq_prod (fun j (x : Fin 4→ℝ) => cubePhase 4 (positionBlock n j) x * g j x) (μ:=fun _ : Fin k => cubeMeasure 4 (origin 4))

#print axioms blockEquiv
#print axioms block_measurePreserving
#print axioms cubeCoeff_product
end Step17Prep.JointRealization
