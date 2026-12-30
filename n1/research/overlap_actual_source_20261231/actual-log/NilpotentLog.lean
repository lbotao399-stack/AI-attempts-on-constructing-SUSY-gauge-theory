import ExponentIdentities

/-! Actual finite connected logarithm of Translations (5), using the
previously checked signed positional source convolution. The logarithm and
geometric inverse are literal finite powers of Z-1, padded by true nilpotence.
The first-position derivative identity yields exp(log Z)=Z. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Log
open Step17Prep.Subset Step17Prep.Exponent
open scoped BigOperators
variable {L : Type}

def aug (Z : Coeff L) : Coeff L := Z-oneCoeff

def UnitEven (grade : L → Bool) (Z : Coeff L) : Prop := Z []=1 ∧ EvenCoeff grade Z

theorem aug_zero (Z : Coeff L) (h : Z []=1) : aug Z []=0 := by simp [aug,oneCoeff,h]
theorem aug_even (grade : L → Bool) (Z : Coeff L) (h : EvenCoeff grade Z) : EvenCoeff grade (aug Z) :=
  even_sub grade Z oneCoeff h (one_even grade)

theorem power_even (grade : L → Bool) (X : Coeff L) (h : EvenCoeff grade X) (n : ℕ) :
    EvenCoeff grade (power grade X n) := by
  induction n with
  | zero => exact one_even grade
  | succ n ih => exact conv_even grade X _ h ih

/-- Literal truncated geometric series on an augmentation coefficient. -/
def truncInv (grade : L → Bool) (X : Coeff L) (N : ℕ) : Coeff L :=
  ∑ n ∈ Finset.range (N+1), ((-1:ℂ)^n) • power grade X n

def actualInv (grade : L → Bool) (Z : Coeff L) : Coeff L := fun w => truncInv grade (aug Z) w.length w

/-- Literal log series on the augmentation, indices k+1=positive powers. -/
def truncLog (grade : L → Bool) (X : Coeff L) (N : ℕ) : Coeff L :=
  ∑ n ∈ Finset.range N, (((-1:ℂ)^n) * ((n+1:ℕ):ℂ)⁻¹) • power grade X (n+1)

def actualLog (grade : L → Bool) (Z : Coeff L) : Coeff L := fun w => truncLog grade (aug Z) w.length w

theorem truncInv_apply (grade : L → Bool) (X : Coeff L) (N : ℕ) (w : List L) :
    truncInv grade X N w = ∑ n ∈ Finset.range (N+1), (-1:ℂ)^n * power grade X n w := by
  simp [truncInv,Finset.sum_apply,smul_eq_mul]

theorem truncLog_apply (grade : L → Bool) (X : Coeff L) (N : ℕ) (w : List L) :
    truncLog grade X N w = ∑ n ∈ Finset.range N, ((-1:ℂ)^n * ((n+1:ℕ):ℂ)⁻¹) * power grade X (n+1) w := by
  simp [truncLog,Finset.sum_apply,smul_eq_mul]

/-- Any larger truncation of the inverse gives the same coefficient. -/
theorem inv_pad (grade : L → Bool) (Z : Coeff L) (hZ : Z []=1) (w : List L) (N : ℕ)
    (hN : w.length ≤ N) : truncInv grade (aug Z) N w = actualInv grade Z w := by
  unfold actualInv
  rw [truncInv_apply,truncInv_apply]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro n hn hnot
  have hn' : w.length < n := by have := Finset.mem_range.not.mp hnot; omega
  rw [power_vanish grade (aug Z) (aug_zero Z hZ) n w hn',mul_zero]

theorem conv_inv_at (grade : L → Bool) (Z A : Coeff L) (hZ : Z []=1) (w : List L) :
    conv grade A (actualInv grade Z) w = conv grade A (truncInv grade (aug Z) w.length) w := by
  unfold conv correctedValue
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [inv_pad grade Z hZ p.kept w.length (split_sublists grade w p hp).2.length_le]

/-- Geometric telescoping, before choosing the nilpotent truncation. -/
theorem geom_telescopes (grade : L → Bool) (X : Coeff L) (N : ℕ) :
    conv grade (oneCoeff+X) (truncInv grade X N) =
      oneCoeff + (-1:ℂ)^N • power grade X (N+1) := by
  induction N with
  | zero => simp [truncInv,conv_one_right]
  | succ N ih =>
    have hi : truncInv grade X (N+1) = truncInv grade X N + (-1:ℂ)^(N+1) • power grade X (N+1) := by
      unfold truncInv
      exact Finset.sum_range_succ _ (N+1)
    rw [hi,conv_add_right,ih,conv_smul_right,conv_add_left,conv_one_left,← power_succ]
    funext w
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_succ]
    ring

/-- The geometric inverse on the same Z is exact at every positional word. -/
theorem conv_actualInv (grade : L → Bool) (Z : Coeff L) (hZ : Z []=1) :
    conv grade Z (actualInv grade Z) = oneCoeff := by
  funext w
  rw [conv_inv_at grade Z Z hZ]
  have h : Z = oneCoeff+aug Z := by unfold aug; abel
  have hh := congrFun (geom_telescopes grade (aug Z) w.length) w
  rw [← h] at hh
  rw [hh]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [power_vanish grade (aug Z) (aug_zero Z hZ) _ w (by omega),mul_zero,add_zero]

theorem actualInv_conv (grade : L → Bool) (Z : Coeff L) (hZ : UnitEven grade Z) :
    conv grade (actualInv grade Z) Z = oneCoeff := by
  rw [← conv_comm_even grade Z _ hZ.2,conv_actualInv grade Z hZ.1]

/-- Signed convolution commutes with the finite geometric sum. -/
theorem conv_truncInv (grade : L → Bool) (X A : Coeff L) (N : ℕ) :
    conv grade A (truncInv grade X N) =
      ∑ n ∈ Finset.range (N+1), ((-1:ℂ)^n) • conv grade A (power grade X n) := by
  induction N with
  | zero => simp [truncInv,conv_one_right]
  | succ N ih =>
    simp only [truncInv] at ih ⊢
    rw [Finset.sum_range_succ (fun n => ((-1:ℂ)^n) • power grade X n) (N+1),
      conv_add_right,conv_smul_right,ih,
      Finset.sum_range_succ (fun n => ((-1:ℂ)^n) • conv grade A (power grade X n)) (N+1)]

/-- Log has empty coefficient zero and is even for even unit Z. -/
theorem actualLog_zero (grade : L → Bool) (Z : Coeff L) : actualLog grade Z []=0 := by simp [actualLog,truncLog_apply]

theorem actualLog_even (grade : L → Bool) (Z : Coeff L) (hZ : EvenCoeff grade Z) :
    EvenCoeff grade (actualLog grade Z) := by
  intro w hw
  by_contra hodd
  apply hw
  unfold actualLog
  rw [truncLog_apply]
  apply Finset.sum_eq_zero
  intro n hn
  have he : power grade (aug Z) (n+1) w=0 := by
    by_contra hp
    exact hodd (power_even grade (aug Z) (aug_even grade Z hZ) _ _ hp)
  rw [he,mul_zero]

/-- Exact cancellation of the positive integer in each derivative of the
alternating logarithm powers. -/
lemma log_multiplier_cancel (n : ℕ) (z : ℂ) :
    (((-1:ℂ)^n)*((n+1:ℕ):ℂ)⁻¹) * ((n+1:ℕ):ℂ) * z = (-1:ℂ)^n*z := by
  have hn : ((n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_assoc ((-1:ℂ)^n),inv_mul_cancel₀ hn,mul_one]

/-- Head of literal log Z is head Z convolved with its exact inverse.
This uses literal powers and no log differentiation axiom. -/
theorem head_actualLog (grade : L → Bool) (Z : Coeff L) (hZ : UnitEven grade Z) (a : L) :
    head a (actualLog grade Z) = conv grade (head a Z) (actualInv grade Z) := by
  funext w
  change truncLog grade (aug Z) (a::w).length (a::w) = _
  rw [List.length_cons,truncLog_apply,conv_inv_at grade Z _ hZ.1,conv_truncInv,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro n hn
  have he := congrFun (head_power_succ grade (aug Z) (aug_even grade Z hZ.2) a n) w
  change power grade (aug Z) (n+1) (a::w) = (n+1:ℕ) • _ at he
  rw [he,nsmul_eq_mul]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [← mul_assoc,log_multiplier_cancel]
  have hh : head a (aug Z) = head a Z := by funext t; simp [head,aug,oneCoeff]
  rw [hh]

/-- exp(log Z)=Z on even unit source coefficients, proved by the actual
anchored uniqueness theorem and exact inverse product. -/
theorem exp_log (grade : L → Bool) (Z : Coeff L) (hZ : UnitEven grade Z) :
    actualExp grade (actualLog grade Z) = Z := by
  apply anchor_unique grade (actualLog grade Z)
  · exact actualExp_anchor grade _ (actualLog_zero grade Z) (actualLog_even grade Z hZ.2)
  · apply (anchor_iff grade (actualLog grade Z) Z).mpr
    refine ⟨hZ.1,fun a => ?_⟩
    rw [head_actualLog grade Z hZ a,conv_assoc,actualInv_conv grade Z hZ,conv_one_right]

#print axioms conv_actualInv
#print axioms actualInv_conv
#print axioms actualLog_zero
#print axioms actualLog_even
#print axioms head_actualLog
#print axioms exp_log
end Step17Prep.Log
