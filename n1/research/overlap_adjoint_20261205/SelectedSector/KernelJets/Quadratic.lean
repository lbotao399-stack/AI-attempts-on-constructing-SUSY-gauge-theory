import KernelJets.Cofactor
import KernelJets.Position
import KernelJets.Whiten

/-! Derivatives of the original real quadratic form of the true marginal precision. Only a single quadratic factor in the Gaussian position occurs at every order. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (A : E → Matrix ι ι ℝ) (u : E)
    (pos : ∀ w, (A w).PosDef)
    (hd : 0 ≤ D) (hb : 0 ≤ B)
    (data : ∀ i j, priced K u D B (fun w => A w i j))
    (inv : ∀ i j, ‖(A u)⁻¹ i j‖ ≤ B)
variable (Z : E → ι → ℝ) {R L : ℝ} (hr : 0 ≤ R) (hl : 0 ≤ L)
    (dz : ContDiff ℝ K Z)
    (velocity : ∀ k, 1 ≤ k → k ≤ K → ‖iteratedFDeriv ℝ k Z u‖ ≤ R*L^k)

def quadraticRate (n K : ℕ) (D B L : ℝ) := L+(invRate n K D B+L)
def quadraticSize (n : ℕ) (B R : ℝ) := (n:ℝ)^3 * B * (1+R)^2

theorem quadraticRate_nn {n K : ℕ} (hd : 0 ≤ D) (hb : 0 ≤ B) (hl : 0 ≤ L) :
    0 ≤ quadraticRate n K D B L :=
  add_nonneg hl (add_nonneg (invRate_nn hd hb) hl)

include pos hd hb data inv hr hl dz velocity in
theorem quadratic :
    priced K u (quadraticRate (Fintype.card ι) K D B L)
      (quadraticSize (Fintype.card ι) B R * energy (Z u))
      (fun w => originalRealQuadratic944 (A w)⁻¹ (Z w)) := by
  let m := (1+R)*Real.sqrt (energy (Z u))
  let n := (Fintype.card ι : ℝ)
  have q (i : ι) := coordinate Z hr hl dz velocity i
  have size : quadraticSize (Fintype.card ι) B R * energy (Z u) =
      n*(m*(n*((n*B)*m))) := by
    unfold n m quadraticSize
    conv_lhs => rw [← Real.sq_sqrt (energy_pos (Z u)).le]
    ring
  rw [size]
  simp only [originalRealQuadratic944,dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial]
  refine uniform_sum (fun i w => Z w i * ∑ j, (A w)⁻¹ i j * Z w j) ?_
  intro i
  refine multiply (q i) (uniform_sum (fun j w => (A w)⁻¹ i j * Z w j) ?_)
  exact fun j => multiply (inverse A u pos hd hb data inv i j) (q j)

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.quadraticRate
#print axioms XuGap.KernelJets.quadraticSize
#print axioms XuGap.KernelJets.quadraticRate_nn
#print axioms XuGap.KernelJets.quadratic
