import PlusQuartet.Sum

/-! A norm identity for the two-spin blocks of the kernel projector and their finite triangle inequality. -/
namespace XuGap.PlusQuartet
noncomputable section
open scoped BigOperators

section
open scoped ComplexConjugate
theorem product (a b c e : ℂ) :
    ‖a*c - b*conj e‖^2 + ‖a*e + b*conj c‖^2 =
    (‖a‖^2 + ‖b‖^2)*(‖c‖^2 + ‖e‖^2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,
    map_add,map_sub,map_mul,starRingEnd_self_apply]
  ring

theorem triangle {ι : Type} [Fintype ι] (f g : ι → ℂ) :
    Real.sqrt (‖∑ i, f i‖^2 + ‖∑ i, g i‖^2) ≤
      ∑ i, Real.sqrt (‖f i‖^2 + ‖g i‖^2) := by
  let h (i : ι) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![f i,g i]
  have a := norm_sum_le Finset.univ h
  simpa only [EuclideanSpace.norm_eq,WithLp.ofLp_sum,Finset.sum_apply,
    Fin.sum_univ_two,h,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one] using a

end

/-! Idempotence on the positive spin block forces overlap through intermediate positions. No frame is selected in the degenerate four-dimensional kernel. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
open ChiralQuartet (slot unitRow overlapSquare minor)
open WeylMaximum (weyl)
open KernelOrder (nullity)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "J" => Site n × Fin 3
local notation "E" => weyl n 0
local notation "Γ" => chir (n:=n)
local notation "d" => ChiralQuartet.diagonal U
variable (i j : Site n × Fin 3)
local notation "Q" => fun (a b : Site n × Fin 3) => P (slot a 0) (slot b 0)
local notation "B" => fun (a b : Site n × Fin 3) => P (slot a 0) (slot b 1)
local notation "M" => fun (a b : Site n × Fin 3) => overlapSquare U b a
local notation "K" => minor U
variable (l : Site n × Fin 3)

theorem nonnegative_block : 0 ≤ M i j :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

include z

theorem symmetry_block : M i j = M j i := by
  have a := ChiralQuartet.symm β U z i j
  unfold minor at a
  rw [mul_comm] at a
  exact (sub_right_inj.mp a).symm

theorem reconstruct (r : Fin 4) :
    P (slot i 0) (slot j r) = ∑ t : J,
      (Q i t * P (slot t 0) (slot j r) + B i t * P (slot t 1) (slot j r)) := by
  have u := congrArg (fun H : Op n => H (slot i 0) (slot j r))
    (PairedCells.projector U id 0)
  change (P * P) (slot i 0) (slot j r) = _ at u
  rw [← u,Matrix.mul_apply,decompose]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mixed β U z i t 2 (Or.inl rfl),mixed β U z i t 3 (Or.inr rfl)]
  simp

theorem transit :
    Real.sqrt (M i j) ≤ ∑ t, Real.sqrt (M i t * M t j) := by
  have u : Q i j = ∑ t : J, (Q i t * Q t j - B i t * conj (B t j)) := by
    refine (reconstruct β U z i j 0).trans (Finset.sum_congr rfl fun t _ => ?_)
    change _ = _ - _ * conj (P (slot t 0) (slot j 1))
    rw [← ChiralQuartet.herm U (slot j 0) (slot t 1),ChiralQuartet.cross β U z j t, map_neg, mul_neg, sub_eq_add_neg]
  have v : B i j = ∑ t : J, (Q i t * B t j + B i t * conj (Q t j)) := by
    refine (reconstruct β U z i j 1).trans (Finset.sum_congr rfl fun t _ => ?_)
    change _ = _ + _ * conj (P (slot t 0) (slot j 0))
    rw [ChiralQuartet.herm,ChiralQuartet.same β U z j t]
  change Real.sqrt (‖Q i j‖^2 + ‖B i j‖^2) ≤ _
  rw [u,v]
  refine (triangle _ _).trans_eq (Finset.sum_congr rfl fun t _ => ?_)
  rw [product]
  rfl

end

/-! A weighted Cauchy bound on the projector entries. Sites where the corresponding row has zero norm give zero in the numerator as well. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
open ChiralQuartet (slot unitRow overlapSquare minor)
open WeylMaximum (weyl)
open KernelOrder (nullity)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "J" => Site n × Fin 3
local notation "E" => weyl n 0
local notation "Γ" => chir (n:=n)
local notation "d" => ChiralQuartet.diagonal U
variable (i j : Site n × Fin 3)
local notation "w" => ∑ i, d i
local notation "ρ" => KernelOrder.density β U 2
local notation "Q" => fun (a b : Site n × Fin 3) => P (slot a 0) (slot b 0)
local notation "B" => fun (a b : Site n × Fin 3) => P (slot a 0) (slot b 1)
local notation "M" => fun (a b : Site n × Fin 3) => overlapSquare U b a
local notation "K" => minor U
variable (l : Site n × Fin 3)

include z

theorem block_left : M i j ≤ d i :=
  (Finset.single_le_sum (fun t _ => nonnegative_block U i t) (Finset.mem_univ j)).trans_eq
    (norm_sum β U z i)

theorem block_zero (h : d i = 0) : M i j = 0 :=
  le_antisymm ((block_left β U z i j).trans_eq h) (nonnegative_block U i j)

theorem cauchy :
    M i j ≤ w * (∑ l, M i l * M l j / d l) := by
  have b (l : J) : 0 ≤ M i l * M l j / d l :=
    div_nonneg (mul_nonneg (nonnegative_block U _ _) (nonnegative_block U _ _))
      (ChiralQuartet.diagonal_nonnegative U _)
  have c := ChiralQuartet.diagonal_nonnegative U
  apply (Real.sqrt_le_sqrt_iff (mul_nonneg (Finset.sum_nonneg (fun i _ => c i))
    (Finset.sum_nonneg (fun l _ => b l)))).mp
  rw [Real.sqrt_mul (Finset.sum_nonneg (fun i _ => c i))]
  refine (transit β U z i j).trans (le_trans ?_ (Real.sum_sqrt_mul_sqrt_le _ c b))
  refine le_of_eq (Finset.sum_congr rfl fun l _ => ?_)
  rw [← Real.sqrt_mul (c l)]
  by_cases h : d l = 0
  · simp [h,block_zero β U z l j h]
  rw [mul_div_cancel₀ _ h]

theorem through (h : w = 2) :
    (∑ l, M i l * M l j / d l) = ∑ l, K i l * K l j / d l := by
  have step (t : J) : K i t * K t j / d t =
      M i t * M t j / d t + (d i*d j)*d t - d i*M t j - M i t*d j := by
    change (d i*d t - M t i) * (d t*d j - M j t) / d t = _
    rw [symmetry_block β U z t i,symmetry_block β U z j t]
    by_cases v : d t = 0
    · simp [v,block_zero β U z t j v,symmetry_block β U z i t,block_zero β U z t i v]
    field_simp
    ring
  simp_rw [step]
  have col : (∑ t, M t j) = d j := by
    simp_rw [fun t => symmetry_block β U z t j]
    exact norm_sum β U z j
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,col,norm_sum β U z,h]
  ring

theorem dominate (h : w = 2) :
    d i*d j ≤ K i j + 2 * ∑ l, K i l * K l j / d l := by
  have b := cauchy β U z i j
  rw [through β U z i j h,h] at b
  change _ ≤ d i*d j - M j i + _
  rw [symmetry_block β U z j i]
  linarith only [b]

end

end
end XuGap.PlusQuartet
#print axioms XuGap.PlusQuartet.product
#print axioms XuGap.PlusQuartet.triangle
#print axioms XuGap.PlusQuartet.nonnegative_block
#print axioms XuGap.PlusQuartet.symmetry_block
#print axioms XuGap.PlusQuartet.reconstruct
#print axioms XuGap.PlusQuartet.transit
#print axioms XuGap.PlusQuartet.block_left
#print axioms XuGap.PlusQuartet.block_zero
#print axioms XuGap.PlusQuartet.cauchy
#print axioms XuGap.PlusQuartet.through
#print axioms XuGap.PlusQuartet.dominate
