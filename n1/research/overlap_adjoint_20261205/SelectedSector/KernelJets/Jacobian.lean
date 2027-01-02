import KernelJets.Density
import KernelJets.Haar

/-! The held measure relative to Haar as in (12.6), and the exact inverse Jacobian at the return to the real Gaussian coordinates. -/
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
variable (β : ℂ) (hp : 0 < β.re)
open MagneticGrid
variable {J : Type} [Fintype J] (j : J → E → ℝ) {c H C : ℝ}
    (hc : 0 < c) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (positive : ∀ i a, 0 < j i a)
    (protect : ∀ i, c ≤ j i u) (jac : ∀ i, priced K u H C (j i))
variable {g : ℝ} (hg : 0 < g) (dim : ℕ)

def held (A : E → Matrix ι ι ℝ) (β : ℂ) (Z : E → ι → ℝ) (j : J → E → ℝ)
    (g : ℝ) (dim : ℕ) (w : E) : ℂ :=
  (((g^dim)⁻¹ / ∏ i, j i w : ℝ) : ℂ) * originalJoinedDensity944 (A w)⁻¹ β (Z w)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include pos hp positive hg in
theorem held_ne (w : E) : held A β Z j g dim w ≠ 0 := by
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (div_ne_zero (by positivity) (Finset.prod_ne_zero_iff.mpr fun i _ => (positive i w).ne')))
    (density_ne (pos w).inv β hp _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include positive hg in
theorem cancel :
    (↑(g^dim * ∏ i, j i u : ℝ) : ℂ) * held A β Z j g dim u =
      originalJoinedDensity944 (A u)⁻¹ β (Z u) := by
  have q : ∏ i, j i u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (positive i u).ne'
  rw [held,← mul_assoc,← Complex.ofReal_mul,
    show (g^dim * ∏ i, j i u) * ((g^dim)⁻¹ / ∏ i, j i u) = 1 by field_simp,
    Complex.ofReal_one,one_mul]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include positive hg in
theorem held_ratio (w : E) :
    held A β Z j g dim w / held A β Z j g dim u =
      ((∏ i, j i u / j i w : ℝ) : ℂ) *
        (originalJoinedDensity944 (A w)⁻¹ β (Z w) / originalJoinedDensity944 (A u)⁻¹ β (Z u)) := by
  have q (v : E) : ∏ i, j i v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (positive i v).ne'
  rw [held,held,mul_div_mul_comm,← Complex.ofReal_div,Finset.prod_div_distrib]
  have hw := q w
  have hu := q u
  congr 2
  field_simp

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.held
#print axioms XuGap.KernelJets.held_ne
#print axioms XuGap.KernelJets.cancel
#print axioms XuGap.KernelJets.held_ratio
