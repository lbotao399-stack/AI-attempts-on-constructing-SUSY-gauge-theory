import TargetGenerationPolynomials.Ordered

/-! The two phase choices in the two-word positivity test determine both components of an off-diagonal entry. The argument only needs reality. -/

namespace TargetGenerationPolynomials
noncomputable section
open Paper TargetReconstruction Filter Topology
open TargetGenerationWords TargetGenerationSeeds
open TargetBareTransport (words)
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate SchwartzMap ContDiff
variable {V : Type} [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ}
  {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ} {u v : Word V}
  {A : ℕ → Set V}
omit [AddCommGroup V] [Module ℂ V] in
theorem hermitian {θ : Word V → Word V} (h : OS W θ)
    (a : future u) (b : future v) :
    W (θ u ++ v) = conj (W (θ v ++ u)) := by
  let w : Fin 2 → Word V := ![u,v]
  have hw : ∀ i, future (w i) := by
    intro i
    fin_cases i
    · exact a
    · exact b
  have real : ∀ x : ℂ,
      (W (θ u ++ u) + x * W (θ u ++ v) + (conj x * W (θ v ++ u) +
          conj x * x * W (θ v ++ v))).im = 0 := by
    intro x
    simpa [w, TargetGenerationWords.form, Fin.sum_univ_two] using
      (h.2.2 2 w hw ![1,x]).2
  have r := real 1
  have s := real (-1)
  have t := real Complex.I
  have q := real (-Complex.I)
  simp [Complex.mul_im] at r s t q
  apply Complex.ext
  · simp only [Complex.conj_re]
    linarith [t,q]
  · simp only [Complex.conj_im]
    linarith [r,s]

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.hermitian
