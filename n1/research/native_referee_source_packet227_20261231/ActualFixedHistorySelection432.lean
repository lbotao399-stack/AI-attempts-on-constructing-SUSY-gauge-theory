import ActualAnalyticCoefficientLite
import ActualRestrictedCurrent432
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! One common physical refinement at all fixed levels. Only coordinate
bounds (eventually, after the given cutoff admits that level) are
needed. Inverse pairs retain exact inversion under the finite sums. -/
namespace ChargeCalibration
open Filter Topology Set
open scoped BigOperators Matrix
noncomputable section

/-- Turn eventual boundedness of each counted actual coordinate into
a bound on that coordinate's full sequence. No uniform initial
onset across the countably many levels is asserted. -/
theorem bounded_of_eventual {ι : Type*} (a : ℕ → ι → ℂ) (M : ι → ℝ)
    (h : ∀ t, ∀ᶠ n in atTop, ‖a n t‖ ≤ M t) :
    ∃ B : ι → ℝ, ∀ n t, ‖a n t‖ ≤ B t := by
  classical
  choose N hN using fun t => eventually_atTop.mp (h t)
  let B := fun t => max (M t) (∑ n ∈ Finset.range (N t), ‖a n t‖)
  refine ⟨B,fun n t => ?_⟩
  by_cases ht : N t ≤ n
  · exact (hN t n ht).trans (le_max_left _ _)
  · have hmem : n ∈ Finset.range (N t) := Finset.mem_range.mpr (not_le.mp ht)
    exact (Finset.single_le_sum (fun k _ => norm_nonneg (a k t)) hmem).trans (le_max_right _ _)

/-- Diagonal selection is performed once across actual inverse
columns, current rows, scalar entries and every admitted word.
The original selected D,r,e are retained by composing histories. -/
theorem common_actual_coordinates {ι : Type*} [Countable ι]
    (a : ℕ → ι → ℂ) (M : ι → ℝ)
    (h : ∀ t, ∀ᶠ n in atTop, ‖a n t‖ ≤ M t) :
    ∃ b : ι → ℂ, ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ t, Tendsto (fun n => a (j n) t) atTop (𝓝 (b t)) := by
  obtain ⟨B,hB⟩ := bounded_of_eventual a M h
  obtain ⟨b,j,hj,_,hl⟩ := ActualAnalyticCoefficientLite.common_coefficients a B hB
  exact ⟨b,j,hj,hl⟩

/-- Multiplication in a fixed finite reading basis is continuous
entry by entry, even if the full canonical array space grows. -/
theorem matrix_product_entry_limit {n : Type*} [Fintype n]
    (A B : ℕ → Matrix n n ℂ) (A₀ B₀ : Matrix n n ℂ)
    (hA : ∀ r s, Tendsto (fun j => A j r s) atTop (𝓝 (A₀ r s)))
    (hB : ∀ r s, Tendsto (fun j => B j r s) atTop (𝓝 (B₀ r s))) (r s : n) :
    Tendsto (fun j => (A j * B j) r s) atTop (𝓝 ((A₀ * B₀) r s)) := by
  simp only [Matrix.mul_apply]
  exact tendsto_finset_sum _ fun k _ => (hA r k).mul (hB k s)

/-- Preserve the literal two-sided inverse along the actual fixed
q limit, not just a lower bound on one physical current row. -/
theorem inverse_pair_limit {n : Type*} [Fintype n] [DecidableEq n]
    (A B : ℕ → Matrix n n ℂ) (A₀ B₀ : Matrix n n ℂ)
    (hA : ∀ r s, Tendsto (fun j => A j r s) atTop (𝓝 (A₀ r s)))
    (hB : ∀ r s, Tendsto (fun j => B j r s) atTop (𝓝 (B₀ r s)))
    (H : ∀ᶠ j in atTop, A j * B j=1 ∧ B j * A j=1) :
    A₀*B₀=1 ∧ B₀*A₀=1 := by
  have hprod (C D : ℕ → Matrix n n ℂ) (C₀ D₀ : Matrix n n ℂ)
      (hC : ∀ r s, Tendsto (fun j => C j r s) atTop (𝓝 (C₀ r s)))
      (hD : ∀ r s, Tendsto (fun j => D j r s) atTop (𝓝 (D₀ r s)))
      (h : ∀ᶠ j in atTop, C j * D j=1) : C₀*D₀=1 := by
    ext r s
    have hlim := matrix_product_entry_limit C D C₀ D₀ hC hD r s
    have hc : Tendsto (fun j => (C j*D j) r s) atTop
        (𝓝 ((1:Matrix n n ℂ) r s)) :=
      tendsto_const_nhds.congr' (h.mono fun j hj => by rw [hj])
    exact tendsto_nhds_unique hlim hc
  exact ⟨hprod A B A₀ B₀ hA hB (H.mono fun _ h => h.1),
    hprod B A B₀ A₀ hB hA (H.mono fun _ h => h.2)⟩

def matrixPairEquiv {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (h : A*B=1 ∧ B*A=1) : (n → ℂ) ≃ₗ[ℂ] (n → ℂ) :=
  LinearEquiv.ofLinear A.mulVecLin B.mulVecLin
    (by rw [← Matrix.mulVecLin_mul,h.1,Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul,h.2,Matrix.mulVecLin_one])

/-- A strict same-history selected matrix pair produces the actual
finite reading equivalence. This is the minimal 6- and 24-dimensional
inverse-column extraction used in ActualMinColumns. -/
theorem selected_pair_equiv {n : Type*} [Fintype n] [DecidableEq n]
    (A B : ℕ → Matrix n n ℂ) (A₀ B₀ : Matrix n n ℂ)
    (hA : ∀ r s, Tendsto (fun j => A j r s) atTop (𝓝 (A₀ r s)))
    (hB : ∀ r s, Tendsto (fun j => B j r s) atTop (𝓝 (B₀ r s)))
    (H : ∀ᶠ j in atTop, A j*B j=1 ∧ B j*A j=1) :
    ∃ E : (n → ℂ) ≃ₗ[ℂ] (n → ℂ),
      E.toLinearMap = A₀.mulVecLin ∧ E.symm.toLinearMap = B₀.mulVecLin := by
  exact ⟨matrixPairEquiv A₀ B₀ (inverse_pair_limit A B A₀ B₀ hA hB H),rfl,rfl⟩

/-- Real normalization data remain real and positive under the same
fixed-q selection if the original uniform inverse bound pays a
positive lower floor. -/
theorem real_limits_pos (a : ℕ → ℝ) (b : ℂ) (d : ℝ) (hd : 0 < d)
    (hlim : Tendsto (fun j => (a j:ℂ)) atTop (𝓝 b))
    (h : ∀ᶠ j in atTop, d ≤ a j) :
    b.im=0 ∧ 0 < b.re := by
  have hre : Tendsto a atTop (𝓝 b.re) := by
    simpa only [Function.comp_apply,Complex.ofReal_re] using
      ((Complex.continuous_re.continuousAt.tendsto).comp hlim)
  have him : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 b.im) := by
    simpa only [Function.comp_apply,Complex.ofReal_im] using
      ((Complex.continuous_im.continuousAt.tendsto).comp hlim)
  exact ⟨tendsto_nhds_unique him tendsto_const_nhds,hd.trans_le (le_of_tendsto hre h)⟩

end
end ChargeCalibration

#print axioms ChargeCalibration.common_actual_coordinates
#print axioms ChargeCalibration.inverse_pair_limit
#print axioms ChargeCalibration.selected_pair_equiv
#print axioms ChargeCalibration.real_limits_pos
