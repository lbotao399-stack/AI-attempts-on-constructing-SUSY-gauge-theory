import LocalColumn
import LocalDiagonal
import PairedWilson

/-! # Reduction of all separated mixed columns to physical bilinear correlations

The same normalized Wilson measure is used on both sides. The only terms
on the right are the vacuum and products on subsets of the specified
sites. No inverse power of a gauge-dependent partition function occurs.
-/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff Reflection
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} {j : ℕ} {d : ℝ}
    (x : Fin j → Lattice N) (cut : Lattice N) {μ : Measure (GaugeField (N*2))}
    [IsFiniteMeasure μ] (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))

include h in
theorem diagonalSum_integral (d : ℝ) :
    Integrable (fun V => diagonalSum x d (fun O => amplitude cut (fermionLinks V) (O V))) μ ∧
    (∫ V, diagonalSum x d (fun O => amplitude cut (fermionLinks V) (O V)) ∂μ) =
      diagonalSum x d (baseMoment cut μ) := by
  have hi (u : List (Lattice N × Bool)) := (amplitude_integrable cut h
    (diagonalProduct_tame u)).norm.const_mul ((d^2/2)^u.length)
  unfold diagonalSum
  refine ⟨integrable_finsetSum _ (fun u _ => hi u),?_⟩
  rw [integral_finsetSum _ (fun u _ => hi u)]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [integral_const_mul]
  congr 1
  exact positive_norm_moment cut (B:=diagonalProduct u)
    (h.mono fun V hV => diagonalProduct_nonneg cut _ hV u (Finset.mem_filter.mp hu).2 V)

include h in
theorem diagonal_moment (d A : ℝ) {O : GaugeField (N*2) → Grassmann N} (ho : Tame O)
    (hb : ∀ V : GaugeField (N*2), Regular (fermionLinks V) →
      ‖amplitude cut (fermionLinks V) (O V)‖ ≤ A *
        diagonalSum x d (fun P => amplitude cut (fermionLinks V) (P V))) :
    (∫ V, ‖amplitude cut (fermionLinks V) (O V)‖ ∂μ) ≤
      A * diagonalSum x d (baseMoment cut μ) := by
  obtain ⟨hi,he⟩ := diagonalSum_integral x cut h d
  rw [← he,← integral_const_mul]
  exact integral_mono_ae (amplitude_integrable cut h ho).norm (hi.const_mul _)
    (h.mono fun V hV => hb V hV)

variable (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
include hw in
theorem diagonal_expectation (d A : ℝ) {O : GaugeField (N*2) → Grassmann N} (ho : Tame O)
    (hb : ∀ V : GaugeField (N*2), Regular (fermionLinks V) →
      ‖amplitude (opposite N) (fermionLinks V) (O V)‖ ≤ A *
        diagonalSum x d (fun P => amplitude (opposite N) (fermionLinks V) (P V))) :
    ‖expectation β w O‖ ≤ A * diagonalSum x d (expectation β w) := by
  let ν := weightLaw (wilsonFamily N β hw)
  have hz := weightLaw_vacuum (wilsonFamily N β hw) (opposite N)
  have e : diagonalSum x d (expectation β w) =
      diagonalSum x d (baseMoment (opposite N) ν) / massPartition (opposite N) ν 0 := by
    rw [diagonalSum,diagonalSum,Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [weightLaw_expectation β hw,norm_div,Complex.norm_real,Real.norm_of_nonneg hz.le,
      mul_div_assoc]
  rw [e,weightLaw_expectation β hw,norm_div,Complex.norm_real,Real.norm_of_nonneg hz.le,
    ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hz.le
  exact (norm_integral_le_integral_norm _).trans
    (diagonal_moment x _ (weightLaw_regular _) d A ho hb)

variable (hd : 0 < d) (hx : Function.Injective x)
    (l : Fin j → Field) (Z : Matrix Field Field ℂ)
include hw hd hx

theorem local_column_wilson :
    ‖expectation β w (column x l Z)‖ ≤
      ((∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) * Real.sqrt j.factorial) *
        diagonalSum x d (expectation β w) := by
  refine diagonal_expectation x β hw d _ (column_tame _ _ _) ?_
  intro V hV
  rw [mul_assoc]
  exact local_column_bound _ _ hV V hd x hx l Z (diagonalSum_nonneg x d _)
    (diagonalSum_bound x d _ _ V)

theorem local_column_wilson_parity (hZ : ∀ a b, ¬ (a.fermionic ↔ b.fermionic) → Z a b = 0) :
    ‖expectation β w (column x l Z)‖ ≤
      ((∏ i, ∑ m, ‖Z (l i) m‖ * pairedFactor d m) *
        Real.sqrt (∑ i, pairedDegree (l i)).factorial) * diagonalSum x d (expectation β w) := by
  refine diagonal_expectation x β hw d _ (column_tame _ _ _) ?_
  intro V hV
  rw [mul_assoc]
  exact local_column_bound_parity _ _ hV V hd x hx l Z (diagonalSum_nonneg x d _)
    (diagonalSum_bound x d _ _ V) hZ

end
end Paper.Occupied
