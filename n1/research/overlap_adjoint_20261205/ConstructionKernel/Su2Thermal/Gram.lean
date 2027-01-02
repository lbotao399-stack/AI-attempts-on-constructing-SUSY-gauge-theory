import Su2Thermal.Sources

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/mass_gap_u04_actual_ward_gram_20261230/WardGramActual.lean at 7b56eecdf. -/
section
noncomputable section
open Thermal.OriginalMeasure Thermal.ActualFiniteSU2OverlapU01
open Thermal.ActualU1SourceWellDefinedU01
namespace Thermal.WardGram
variable {N k : ℕ} {n : Shape}

def kernel (U : Config n) (m : ℝ) : Kernel (slotCount n) :=
  orderedMatrix (majoranaMatrix U m)

def augmented (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ) :=
  border (kernel U m) (orderRows f)

theorem continuous_kernel (U : Config n) : Continuous (kernel U) := by
  apply continuous_matrix
  intro i j
  change Continuous fun a => majoranaMatrix U a ((slotOrder n).symm i) ((slotOrder n).symm j)
  exact (continuous_apply _).comp ((continuous_apply _).comp (mass_continuous U))

attribute [local instance] slot_nonzero

theorem live_square (β : ℝ) (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ)
    (e : Even n.space) (ha : gaugeDensity β U ≠ 0) (hm : 0 ≤ m) :
    fieldWord U m k f ^ 2 = (augmented U m f).det := by
  have hw : Continuous (fun t => fieldWord U t k f ^ 2) :=
    (orderedWord_continuous _ _ (kernel U) (fun _ => orderRows f)
      (continuous_kernel U) continuous_const).pow 2
  have hd : Continuous (fun t => (augmented U t f).det) :=
    continuous_border _ (continuous_kernel U)
  have h : m ∈ closure (Set.Ioi (0:ℝ)) := by rwa [closure_Ioi,Set.mem_Ici]
  apply closure_minimal _ (isClosed_eq hw hd) h
  intro x hx
  have s : Skew (kernel U x) := skew_majorana β U x ha
  have hu := (pfaffian_ne_iff _ (slot_even n) s).mp (vacuum_nonzero β U x e ha hx)
  exact rows_border _ (orderRows f) (slot_even n) s hu

end Thermal.WardGram
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u04_actual_ward_gram_20261230/WardGramPencil.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open Thermal.ActualFiniteSU2OverlapU01 Thermal.OriginalMeasure
open Thermal.ActualU1WilsonFrameU01
namespace Thermal.WardGram
variable {n : Shape}

theorem order_identity : orderedMatrix (1 : Op n) = 1 :=
  map_one (Matrix.reindexAlgEquiv ℂ ℂ (slotOrder n))

theorem order_unitary (A : Op n) (h : star A * A = 1) :
    star (orderedMatrix A) * orderedMatrix A = 1 := by
  change orderedMatrix (star A) * orderedMatrix A = 1
  rw [← order_mul,h,order_identity]

theorem charge_isometry : star (charge (n := n)) * charge = 1 := by
  have h : star chargeSpin = -chargeSpin := by
    rw [charge_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [charge,liftSpin_star,h,liftSpin_neg]
  exact charge_inverse

def first (n : Shape) := orderedMatrix (charge (n := n))

theorem first_unit (n : Shape) : star (first n) * first n = 1 :=
  order_unitary _ charge_isometry

variable (β : ℝ) (U : Config n)

def second := orderedMatrix (charge * (chir * polarity (wilsonH U)))

theorem second_unit (ha : gaugeDensity β U ≠ 0) :
    star (second U) * second U = 1 := by
  apply order_unitary
  rw [star_mul,mul_assoc,← mul_assoc (star charge),charge_isometry,one_mul,
    unitary_factor β U ha]

theorem pencil (m : ℝ) : kernel U m =
    (((1+m)/2:ℝ):ℂ) • first n + (((1-m)/2:ℝ):ℂ) • second U := by
  have h : massive U m = (((1+m)/2:ℝ):ℂ) • (1 : Op n) +
      (((1-m)/2:ℝ):ℂ) • (chir * polarity (wilsonH U)) := by
    unfold massive overlap
    push_cast
    module
  unfold kernel majoranaMatrix
  rw [h,mul_add,mul_smul_comm,mul_smul_comm,mul_one]
  rfl

end Thermal.WardGram
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u04_actual_ward_gram_20261230/WardGramBounds.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open Thermal.ActualFiniteSU2OverlapU01 Thermal.OriginalMeasure
namespace Thermal.WardGram
variable {n : Shape} (β : ℝ) (U : Config n) (m : ℝ)
attribute [local instance] slot_nonzero

theorem kernel_contract (ha : gaugeDensity β U ≠ 0)
    (hm : 0 ≤ m) (ht : m ≤ 1) : ‖kernel U m‖ ≤ 1 := by
  rw [pencil]
  have h := two_upper _ _ (first_unit n) (second_unit β U ha)
    (a := (1+m)/2) (b := (1-m)/2) (by linarith) (by linarith)
  exact h.trans (by linarith)

theorem kernel_unit (e : Even n.space) (ha : gaugeDensity β U ≠ 0)
    (hm : 0 < m) : IsUnit (kernel U m) :=
  (pfaffian_ne_iff _ (slot_even n) (skew_majorana β U m ha)).mp
    (vacuum_nonzero β U m e ha hm)

theorem inverse_bound (e : Even n.space) (ha : gaugeDensity β U ≠ 0)
    (hm : 0 < m) (ht : m ≤ 1) : ‖(kernel U m)⁻¹‖ ≤ m⁻¹ := by
  have hu := kernel_unit β U m e ha hm
  have h := two_lower _ _ (kernel U m)⁻¹ (first_unit n) (second_unit β U ha)
    (a := (1+m)/2) (b := (1-m)/2) (by linarith) (by linarith)
  rw [← pencil, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    norm_one,show (1+m)/2 - (1-m)/2 = m by ring] at h
  rwa [← one_div m, le_div_iff₀ hm, mul_comm]

end Thermal.WardGram
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u04_actual_ward_gram_20261230/WardGramAbsolute.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open Thermal.ActualFiniteSU2OverlapU01 Thermal.OriginalMeasure
namespace Thermal.WardGram
variable {n : Shape} {k : ℕ}

theorem len_order (v : Slot n → ℂ) : len (orderRow v) = len v := by
  have h : len (orderRow v) ^ 2 = len v ^ 2 := by
    rw [len_sq,len_sq]
    exact Equiv.sum_comp (slotOrder n).symm (fun i => ‖v i‖ ^ 2)
  nlinarith [len_nonneg (orderRow v),len_nonneg v]

attribute [local instance] slot_nonzero
variable (β : ℝ) (U : Config n) (m : ℝ) (f : Fin k → Slot n → ℂ)

theorem normalize_word : ‖fieldWord U m k f‖ =
    (∏ i, len (f i)) * ‖fieldWord U m k (fun i => normalized (f i))‖ := by
  let g := orderRows (fun i => normalized (f i))
  have eq : (fun i => (len (f i):ℂ) • g i) = orderRows f := by
    funext i j
    exact congrFun (restore (f i)) ((slotOrder n).symm j)
  have he := (linearWord (kernel U m) k).map_smul_univ
    (fun i => (len (f i):ℂ)) g
  rw [eq,smul_eq_mul] at he
  have e := congrArg norm he
  rw [norm_mul,norm_prod] at e
  have t (i : Fin k) : ‖(len (f i):ℂ)‖ = len (f i) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (len_nonneg _)]
  simp only [t] at e
  exact e

theorem unit_word (e : Even n.space) (ha : gaugeDensity β U ≠ 0)
    (hm : 0 ≤ m) (ht : m ≤ 1) (hf : ∀ i, len (f i) ≤ 1) :
    ‖fieldWord U m k f‖ ≤ 1 := by
  have he : energy (Matrix.of (orderRows f)) ≤ k := by
    rw [energy_rows]
    calc
      _ ≤ ∑ _ : Fin k, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        change len (orderRow (f i)) ^ 2 ≤ 1
        rw [len_order]
        nlinarith [len_nonneg (f i), hf i]
      _ = _ := by simp
  have h := block_unit (kernel U m) (Matrix.of (orderRows f))ᵀ (Matrix.of (orderRows f))
    (kernel_contract β U m ha hm ht) (by rw [energy_transpose,Fintype.card_fin];linarith)
  change ‖(augmented U m f).det‖ ≤ 1 at h
  rw [← live_square β U m f e ha hm,norm_pow] at h
  nlinarith

theorem absolute (e : Even n.space) (ha : gaugeDensity β U ≠ 0)
    (hm : 0 ≤ m) (ht : m ≤ 1) :
    ‖fieldWord U m k f‖ ≤ ∏ i, len (f i) := by
  rw [normalize_word]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => len_nonneg _)
    (unit_word β U m _ e ha hm ht fun i => len_normalized (f i))

end Thermal.WardGram
end
end
