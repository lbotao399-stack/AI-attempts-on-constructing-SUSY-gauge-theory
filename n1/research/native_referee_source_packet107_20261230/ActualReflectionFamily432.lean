import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
noncomputable section
namespace ActualReflectionFamily432
open scoped BigOperators ComplexConjugate
open Filter Topology

/-- Compensated original/heat numerator entries and their respective
integrated vacua. Only these global positive numbers are divided. -/
theorem normalized_entry (P H : ℂ) {D E δ M : ℝ}
    (hD : 0<D) (hE : 0<E) (he : ‖P-H‖≤δ)
    (hz : |D-E|≤δ) (hH : ‖H‖≤M) :
    ‖P/(D:ℂ)-H/(E:ℂ)‖ ≤ δ/D+M*δ/(D*E) := by
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hh : (E:ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  have eq : P/(D:ℂ)-H/(E:ℂ) =
      (P-H)/(D:ℂ) + H*((E:ℂ)-(D:ℂ))/((D:ℂ)*(E:ℂ)) := by
    field_simp; ring
  rw [eq]
  calc
    _ ≤ ‖(P-H)/(D:ℂ)‖+‖H*((E:ℂ)-(D:ℂ))/((D:ℂ)*(E:ℂ))‖ := norm_add_le _ _
    _ = ‖P-H‖/D + ‖H‖*|E-D|/(D*E) := by
      simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hD,abs_of_pos hE,← Complex.ofReal_sub]
    _ ≤ _ := by
      have hED : |E-D|≤δ := by rwa [abs_sub_comm]
      have hM : 0≤M := (norm_nonneg _).trans hH
      exact add_le_add (div_le_div_of_nonneg_right he hD.le)
        (div_le_div_of_nonneg_right (mul_le_mul hH hED (abs_nonneg _) hM)
          (mul_nonneg hD.le hE.le))

variable {I : Type} [Fintype I]

def realForm (c : I→ℂ) (A : I→I→ℂ) : ℝ :=
  (∑ i, ∑ j, c i*conj (c j)*A i j).re

theorem form_diff (c : I→ℂ) (A B : I→I→ℂ) {ε : ℝ}
    (h : ∀ i j, ‖A i j-B i j‖≤ε) :
    |realForm c A-realForm c B| ≤ ε*(∑ i, ‖c i‖)^2 := by
  unfold realForm
  rw [← Complex.sub_re]
  have e :
      (∑ i, ∑ j, c i*conj (c j)*A i j) -
      (∑ i, ∑ j, c i*conj (c j)*B i j) =
      ∑ i, ∑ j, c i*conj (c j)*(A i j-B i j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  calc
    _ ≤ ‖∑ i, ∑ j, c i*conj (c j)*(A i j-B i j)‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ‖∑ j, c i*conj (c j)*(A i j-B i j)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖c i*conj (c j)*(A i j-B i j)‖ :=
      Finset.sum_le_sum fun _ _=>norm_sum_le _ _
    _ = ∑ i, ∑ j, ‖c i‖*‖c j‖*‖A i j-B i j‖ := by
      simp only [norm_mul,Complex.norm_conj]
    _ ≤ ∑ i, ∑ j, ‖c i‖*‖c j‖*ε := by
      exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>
        mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by
      rw [pow_two,Finset.sum_mul_sum,Finset.mul_sum]
      simp_rw [Finset.mul_sum,mul_comm ε]

/-- Fixed finite family actual reflected-word error. B is the
normalized positive auxiliary matrix, derived by the actual half
Gram source; A is the normalized physical matrix. -/
theorem physical_reflected_bound (c : I→ℂ) (A B : I→I→ℂ) {ε : ℝ}
    (h : ∀ i j, ‖A i j-B i j‖≤ε)
    (hB : 0≤realForm c B) :
    -(ε*(∑ i, ‖c i‖)^2) ≤ realForm c A := by
  have h' := (abs_le.mp (form_diff c A B h)).1
  linarith

/-- Common fixed-period selected physical vacuum lower and compensated
heat vacuum difference produce a strictly positive integrated heat normalizer. -/
theorem heat_vacuum_pos {D E d δ : ℝ} (_hd : 0<d) (hD : d≤D)
    (hδ : δ<d) (h : |D-E|≤δ) : 0<E := by
  have h' := (abs_le.mp h).2
  linarith

/-- Direct actual finite-rank reflected form after respective A scalars:
P,H are the complete marked numerators of the same word family. -/
theorem own_vac_reflected_bound (c : I→ℂ) (P H : I→I→ℂ)
    {D E δ M : ℝ} (hD : 0<D) (hE : 0<E)
    (h : ∀ i j, ‖P i j-H i j‖≤δ) (hz : |D-E|≤δ)
    (hM : ∀ i j, ‖H i j‖≤M)
    (hGram : 0≤realForm c (fun i j=>H i j/(E:ℂ))) :
    -((δ/D+M*δ/(D*E))*(∑ i, ‖c i‖)^2) ≤
      realForm c (fun i j=>P i j/(D:ℂ)) :=
  physical_reflected_bound c _ _
    (fun i j=>normalized_entry (P i j) (H i j) hD hE (h i j) hz (hM i j)) hGram

theorem form_tendsto (c : I→ℂ) (A : ℕ→I→I→ℂ) (B : I→I→ℂ)
    (h : ∀ i j, Tendsto (fun n=>A n i j) atTop (𝓝 (B i j))) :
    Tendsto (fun n=>realForm c (A n)) atTop (𝓝 (realForm c B)) := by
  unfold realForm
  apply (Complex.continuous_re.tendsto _).comp
  exact tendsto_finsetSum _ (fun i _=>tendsto_finsetSum _ (fun j _=>
    tendsto_const_nhds.mul (h i j)))

/-- Actual nested use: once at each fixed period on its selected cutoffs,
then again along the common period sequence (ε can be zero). No
uniform-in-period cutoff onset is used. -/
theorem limit_reflected (c : I→ℂ) (A : ℕ→I→I→ℂ) (B : I→I→ℂ)
    (ε : ℕ→ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hA : ∀ i j, Tendsto (fun n=>A n i j) atTop (𝓝 (B i j)))
    (h : ∀ᶠ n in atTop, -(ε n*(∑ i, ‖c i‖)^2) ≤ realForm c (A n)) :
    0≤realForm c B := by
  have hh := (he.mul_const ((∑ i, ‖c i‖)^2)).neg
  simp only [zero_mul,neg_zero] at hh
  exact le_of_tendsto_of_tendsto hh (form_tendsto c A B hA) h

#print axioms ActualReflectionFamily432.normalized_entry
#print axioms ActualReflectionFamily432.form_diff
#print axioms ActualReflectionFamily432.physical_reflected_bound
#print axioms ActualReflectionFamily432.heat_vacuum_pos
#print axioms ActualReflectionFamily432.own_vac_reflected_bound
#print axioms ActualReflectionFamily432.form_tendsto
#print axioms ActualReflectionFamily432.limit_reflected
end ActualReflectionFamily432
