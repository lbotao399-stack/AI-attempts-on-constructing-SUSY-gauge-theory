import StrengthSigma
import StrengthRows

/-! # Time-ordered two-point functions with fermionic mixing rows

Parseval in colour and Cauchy–Schwarz in the positions preserve the
second mass coefficient, including the time-ordering factor.
-/
namespace Paper.Reflection
open Occupied MeasureTheory ConnectedCutoff
open scoped SchwartzMap
noncomputable section
variable {N : ℕ+} (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (h : ∀ᵐ U ∂weightLaw (wilsonFamily N β hw),
      ∃ k : ℤ, latticeIndex (opposite N) (fermionLinks U) = 4*k)
    (Z : Matrix Field Field ℂ)
    (hZ : ∀ m a : Field, ¬ (m.fermionic ↔ a.fermionic) → Z m a = 0)
    (l : Fin 2 → Field) (hl : ∀ i, (l i).fermionic)
    {D : ℝ} (hD : ∀ i, ∑ a, ‖Z (l i) a‖ ≤ D)
include h hZ hl hD

theorem strength_column_bound (x : Fin 2 → Lattice N) (hd : x 0 ≠ x 1) :
    ‖expectation β w (column x l Z)‖^2 ≤
    D^4 * ∑ b : Fin 2 → Bool, ‖sigmaSiteMoment (opposite N)
      (weightLaw (wilsonFamily N β hw)) (fun i => (x i,b i))‖ := by
  have hc := strength_rows_chiral β hw h _ _ hd (chiral_two_upper β hw x hd)
    Z hZ _ _ (hl 0) (hl 1) (hD 0) (hD 1)
  rw [mul_left_comm (D^4) (4:ℝ)] at hc
  have e : column x l Z =
      fun U => mixedField Z (x 0) U (l 0) * mixedField Z (x 1) U (l 1) := by
    funext U
    simp only [column,List.ofFn_succ,List.ofFn_zero,List.prod_nil,List.prod_cons,mul_one]
    rfl
  rw [e]
  exact le_of_mul_le_mul_left hc (by norm_num)

theorem strength_ordered_bound (a : ℝ) (f : 𝓢(Fin 2 → Space,ℂ)) (hf : TimeOrdered f) :
    let μ := weightLaw (wilsonFamily N β hw)
    ‖latticeCorrelation (N:=N) a β w Z l f‖^2 ≤
      (∑ x : Fin 2 → Lattice N, ‖(a:ℂ)^(4*2) * f (fun i => position a (x i))‖^2) *
        (D^4 * (massCoeff (opposite N) μ 2 / massPartition (opposite N) μ 0)) := by
  classical
  intro μ
  let S := Finset.univ.filter fun x : Fin 2 → Lattice N => f (fun i => position a (x i)) ≠ 0
  have ho (x : Fin 2 → Lattice N) (hx : x ∈ S) :
      StrictAnti ((fun y : Lattice N => position a y 3) ∘ x) :=
    hf.2 (subset_tsupport _ (Finset.mem_filter.mp hx).2)
  have ht := sigma_ordered (opposite N) μ (weightLaw_regular _) (j:=2)
    (by have hn : 1 ≤ N.val^4 := Nat.one_le_pow _ _ N.pos; omega)
    (fun y => position a y 3) S ho
  let g (x : Fin 2 → Lattice N) := (a:ℂ)^(4*2) * f (fun i => position a (x i))
  let z (x : Fin 2 → Lattice N) := expectation β w (column x l Z)
  have he : latticeCorrelation (N:=N) a β w Z l f = ∑ x ∈ S, g x * z x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro x hx hn
    have hz : f (fun i => position a (x i)) = 0 := by
      by_contra hu
      exact hn (Finset.mem_filter.mpr ⟨hx,hu⟩)
    rw [show g x = 0 from mul_eq_zero_of_right _ hz,zero_mul]
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul (g _) (z _)]
  refine (Finset.sum_mul_sq_le_sq_mul_sq S (fun x => ‖g x‖) (fun x => ‖z x‖)).trans
    (mul_le_mul (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => sq_nonneg _)) ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ D^4))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  apply strength_column_bound β hw h Z hZ l hl hD x
  intro hxy
  exact (show (0:Fin 2) ≠ 1 by decide)
    ((ho x hx).injective (congrArg (fun y : Lattice N => position a y 3) hxy))

end
end Paper.Reflection
