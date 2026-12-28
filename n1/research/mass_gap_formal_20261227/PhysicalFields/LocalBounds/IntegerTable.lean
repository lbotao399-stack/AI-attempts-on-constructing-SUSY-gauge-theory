import LocalBounds.GraphDamping
import LocalBounds.Table
/-! Put the actual positive-integer energy cuts into an absolutely
summable matrix of shell pairs. Extend its linear summation map off
the summability submodule only to compare images of finite-dimensional
spaces. The value at every physical cut family is the ordinary sum. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}

local notation "OpH" => H →L[ℂ] H

variable {n : ℕ} {M : ℝ} {X : ℕ → H →L[ℂ] H}

def Compose.integerBound (X : ℕ → OpH) (M : ℝ) (n : ℕ) : Prop :=
  0 ≤ M ∧ ∀ k : ℕ, ‖X k‖ ≤ M * (1+(k:ℝ))^n

omit [CompleteSpace H] in
theorem Compose.integer_raise (h : integerBound X M n) {m : ℕ} (e : n ≤ m) :
    integerBound X M m := by
  exact ⟨h.1,fun k => (h.2 k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by simp) e) h.1)⟩

def Compose.shellMatrix (s : Sector D) (n : ℕ) (p : ℕ × ℕ) :
    (ℕ → OpH) →ₗ[ℂ] OpH :=
  (tableWeight (n+3) p : ℂ) •
    ((ContinuousLinearMap.mulLeftRight ℂ _ (s.panel p.1) (s.panel p.2)).toLinearMap.comp
      (LinearMap.proj (p.1+p.2)))

theorem Compose.shell_matrix_apply (s : Sector D) (n : ℕ) (p : ℕ × ℕ) (X : ℕ → OpH) :
    shellMatrix s n p X = tableWeight (n+3) p • (s.panel p.1 * X (p.1+p.2) * s.panel p.2) := by
  rw [← Complex.coe_smul]
  rfl

theorem Compose.shell_matrix_norm (s : Sector D) (h : integerBound X M n) (p : ℕ × ℕ) :
    ‖shellMatrix s n p X‖ ≤ M * tableBound p := by
  rw [shell_matrix_apply]
  apply table_weigh h.1
  refine (block_norm _ _ _ (s.panel_contract p.1) (s.panel_contract p.2)).trans ?_
  have a := (integer_raise h (Nat.le_succ n)).2 (p.1+p.2)
  simpa only [Nat.cast_add,Chart.cap,add_assoc] using a

theorem Compose.shell_matrix_sum (s : Sector D) (h : integerBound X M n) :
    Summable (fun p => shellMatrix s n p X) :=
  Summable.of_norm_bounded _ (table_summable.mul_left M) (shell_matrix_norm s h)

def Compose.matrixDomain (s : Sector D) (n : ℕ) : Submodule ℂ (ℕ → OpH) where
  carrier := {X | Summable (fun p => shellMatrix s n p X)}
  zero_mem' := by simp only [Set.mem_setOf_eq,map_zero]; exact summable_zero
  add_mem' := by
    intro X Y hx hy
    simp only [Set.mem_setOf_eq,map_add]
    exact Summable.add hx hy
  smul_mem' := by
    intro c X hx
    simp only [Set.mem_setOf_eq,map_smul]
    exact Summable.const_smul c hx

def Compose.sumMatrix (s : Sector D) (n : ℕ) : matrixDomain s n →ₗ[ℂ] OpH where
  toFun X := ∑' p, shellMatrix s n p X.val
  map_add' X Y := by
    simp only [Submodule.coe_add,map_add]
    exact Summable.tsum_add X.property Y.property
  map_smul' c X := by
    simp only [Submodule.coe_smul_of_tower,map_smul,RingHom.id_apply]
    exact Summable.tsum_const_smul c X.property

def Compose.integerTable (s : Sector D) (n : ℕ) : (ℕ → OpH) →ₗ[ℂ] OpH :=
  (sumMatrix s n).exists_extend.choose

theorem Compose.integer_table_sum (s : Sector D) (h : integerBound X M n) :
    integerTable s n X = ∑' p, shellMatrix s n p X :=
  DFunLike.congr_fun (sumMatrix s n).exists_extend.choose_spec ⟨X,shell_matrix_sum s h⟩

theorem Compose.integer_table_norm (s : Sector D) (h : integerBound X M n) :
    ‖integerTable s n X‖ ≤ M * ∑' p, tableBound p := by
  rw [integer_table_sum s h,← tsum_mul_left]
  have normsum : Summable (fun p => ‖shellMatrix s n p X‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (shell_matrix_norm s h) (table_summable.mul_left M)
  exact (norm_tsum_le_tsum_norm normsum).trans
    (normsum.tsum_le_tsum (shell_matrix_norm s h) (table_summable.mul_left M))

#print axioms XuGap.Compose.integer_raise
#print axioms XuGap.Compose.shell_matrix_apply
#print axioms XuGap.Compose.shell_matrix_norm
#print axioms XuGap.Compose.shell_matrix_sum
#print axioms XuGap.Compose.integer_table_sum
#print axioms XuGap.Compose.integer_table_norm
end XuGap
