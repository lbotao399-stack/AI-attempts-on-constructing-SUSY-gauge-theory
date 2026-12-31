import KernelJets.Variation

/-! The inputs concern only the covariance, actual coordinates and Haar factors. Their derivatives are local bounds on one smooth extension of the protected chart. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
open Filter Topology MeasureTheory MagneticGrid
open scoped ENNReal
variable {ι : Type} [Fintype ι] {chart : Set (ι → ℝ)}
variable [DecidableEq ι] {J : Type} [Fintype J]
    {A : E → Matrix ι ι ℝ} {β : ℂ} {Z : chart → E → ι → ℝ}
    {j : chart → J → E → ℝ} {g R L c H C : ℝ} {dim : ℕ}

structure Motion (K : ℕ) (u : E) (A : E → Matrix ι ι ℝ) (β : ℂ) (Z : chart → E → ι → ℝ)
    (j : chart → J → E → ℝ) (g D B R L c H C : ℝ) : Prop where
  pos : ∀ w, (A w).PosDef
  realPart : 0 < β.re
  scale : 0 < g
  hd : 0 ≤ D
  hb : 0 ≤ B
  hr : 0 ≤ R
  hl : 0 ≤ L
  hc : 0 < c
  hH : 0 ≤ H
  hC : 0 ≤ C
  center : ∀ z, Z z u = z.val
  smooth : ∀ z, ContDiff ℝ K (Z z)
  measure : ∀ w, Measurable (fun z => Z z w)
  positive : ∀ z i w, 0 < j z i w
  haar : ∀ i w, Measurable (fun z => j z i w)
  matrix : ∀ᶠ w in 𝓝 u,
    (∀ i l, priced K w D B (fun a => A a i l)) ∧
    (∀ i l, ‖(A w)⁻¹ i l‖ ≤ B)
  move : ∀ᶠ w in 𝓝 u, ∀ z k, 1 ≤ k → k ≤ K → ‖iteratedFDeriv ℝ k (Z z) w‖ ≤ R*L^k
  chartBounds : ∀ᶠ w in 𝓝 u, ∀ z i, c ≤ j z i w ∧ priced K w H C (j z i)

def change (A : E → Matrix ι ι ℝ) (u : E) (β : ℂ) (Z : chart → E → ι → ℝ)
    (j : chart → J → E → ℝ) (g : ℝ) (dim : ℕ) (z : chart) (w : E) : ℂ :=
  held A β (Z z) (j z) g dim w / held A β (Z z) (j z) g dim u

variable (m : Motion K u A β Z j g D B R L c H C) (dim : ℕ)

include m in
theorem Motion.nz (z : chart) (w : E) : held A β (Z z) (j z) g dim w ≠ 0 :=
  held_ne A m.pos (Z z) β m.realPart (j z) (m.positive z) m.scale dim w

include m in
theorem Motion.recover (z : chart) (w : E) :
    originalJoinedDensity944 (A u)⁻¹ β z.val * change A u β Z j g dim z w =
      (↑(g^dim * ∏ i, j z i u : ℝ) : ℂ) * held A β (Z z) (j z) g dim w := by
  have e := cancel A u (Z z) β (j z) (m.positive z) m.scale dim
  rw [m.center z] at e
  rw [← e,change,mul_assoc,mul_div_cancel₀ _ (m.nz dim z u)]

include m in
theorem Motion.measured (w : E) : Measurable (fun z => change A u β Z j g dim z w) := by
  have mh (a : E) : Measurable (fun z => held A β (Z z) (j z) g dim a) := by
    have q := (originalRealQuadraticMeas944 (A a)⁻¹).comp (m.measure a)
    have h (i : J) := m.haar i a
    unfold held originalJoinedDensity944
    fun_prop
  exact (mh w).div (mh u)

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.Motion
#print axioms XuGap.KernelJets.change
#print axioms XuGap.KernelJets.Motion.nz
#print axioms XuGap.KernelJets.Motion.recover
#print axioms XuGap.KernelJets.Motion.measured
