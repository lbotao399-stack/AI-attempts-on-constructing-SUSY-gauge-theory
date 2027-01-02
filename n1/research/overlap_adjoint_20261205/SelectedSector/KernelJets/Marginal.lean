import KernelJets.Selection
import Guarded.Events

/-! The reference measure has precision given by the inverse of the selected covariance. The unscaled full covariance bound implies the cap used here. -/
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
variable (m : Motion K u A β Z j g D B R L c H C) (dim : ℕ)
variable {γ : Type} [Fintype γ]
open GroupedPaths
variable (s : Selection γ ι K u)
    {χ J₀ : Type} [Fintype χ] (coord : J₀ × χ ↪ ι) (old : Finset J₀)
    {Kc a : ℝ}
open Guarded

theorem selected_cap {I : Type} [Fintype I] [DecidableEq I]
    (C₀ : Matrix I I ℝ) (e : ι ↪ I) {y b : ℝ} (hy : 0 < y) (hb : 0 < β.re)
    (pos : C₀.PosDef) (bound : (b • (1 : Matrix I I ℝ)-C₀).PosSemidef) :
    (y • C₀.submatrix e e).PosDef ∧
    (((y/β.re*b) • (1 : Matrix ι ι ℝ)) - β.re⁻¹ • (y • C₀.submatrix e e)).PosSemidef := by
  refine ⟨originalPositiveCovarianceScale944 (originalSelectedCovariancePD944 C₀ pos e) hy,?_⟩
  rw [smul_smul,← div_eq_inv_mul]
  exact (originalSelectedRealCovariance944 C₀ pos bound hy hb e).2.1

structure Support (s : Selection γ ι K u) (A : E → Matrix ι ι ℝ)
    (β : ℂ) (Kc a R : ℝ) (coord : J₀ × χ ↪ ι) (old : Finset J₀)
    (chart : Set (ι → ℝ)) : Prop where
  pos : 0 < Kc
  cap : (Kc • (1 : Matrix ι ι ℝ) - β.re⁻¹ • A u).PosSemidef
  tail : 0 ≤ a
  tilt : 2*a ≤ 1/(2*Kc)
  small : ∀ i, 16*(∑ g, count (s.endpoints g) i*s.x g) ≤ 1/(2*Kc)
  event : ∀ z ∈ chart, ∀ i ∈ old, large coord R z i

omit [Fintype J] in
include m in
theorem assemble (h : Support s A β Kc a R coord old chart) :
    GaussianData (A u)⁻¹ (β.re⁻¹ • A u) β Kc 2 a R 1 0 (embed coord old)
      (count ∘ s.endpoints) s.x s.center (fun _ => 1) chart where
  positive := (m.pos u).inv
  realPart := m.realPart
  pos := h.pos
  inverse := by
    rw [smul_mul_assoc,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ m.realPart.ne',one_smul]
    exact Matrix.nonsing_inv_mul _ (m.pos u).det_pos.ne'.isUnit
  cap := h.cap
  tail := h.tail
  tilt := h.tilt
  nn g := count_nn (s.endpoints g)
  price := s.nn
  rows g := count_row (s.endpoints g)
  small := h.small
  coeff := zero_le_one
  event z hz i := h.event z hz i.val i.property
  ratioBound g z _ := s.value g z
  scoreBound _ _ := by simp [scorePrice]

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.selected_cap
#print axioms XuGap.KernelJets.Support
#print axioms XuGap.KernelJets.assemble
