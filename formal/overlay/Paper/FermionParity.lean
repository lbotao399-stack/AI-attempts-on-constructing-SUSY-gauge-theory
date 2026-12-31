import Paper.Smeared
import Paper.Step11

/-! # Odd products vanish even on the diagonals

Parity uses no index restriction, separation, gauge estimate or
invertibility of the gluino matrix. The hypothesis on the rows
is exactly the one in SuperYangMills. -/

namespace Paper.Axial
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+} {k : ℕ}

def fieldParity : Field → ℂ
  | .bilinear _ => 1
  | .strength _ _ _ => -1

lemma parity_field (x : Lattice N) (U : GaugeField (N*2)) (m : Field) :
    subst (-1 : FieldOp N) (latticeField x U m) = fieldParity m • latticeField x U m := by
  have g (p : Component N) : subst (-1 : FieldOp N) (gluino p) = -gluino p := by
    change subst _ (gen p) = -gen p
    rw [← diagonal_one,diagonal_neg,subst_diagonal]
    simp
  cases m <;> simp only [latticeField,fieldParity,map_sum,map_sub,map_smul,map_nsmul,map_one,map_mul,
    g,neg_mul_neg,one_smul,neg_smul,smul_neg,Finset.sum_neg_distrib]

variable (Z : Matrix Field Field ℂ)
  (p : ∀ l m : Field, ¬ (l.fermionic ↔ m.fermionic) → Z l m = 0)
include p

lemma parity_row (x : Lattice N) (U : GaugeField (N*2)) (l : Field) :
    subst (-1 : FieldOp N) (∑ m, Z l m • latticeField x U m) =
      fieldParity l • ∑ m, Z l m • latticeField x U m := by
  rw [map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul,parity_field,smul_comm (Z l m)]
  by_cases e : l.fermionic ↔ m.fermionic
  · have a : fieldParity l = fieldParity m := by
      cases m <;> cases l <;> simp [Field.fermionic,fieldParity] at e ⊢
    rw [a]
  rw [p _ _ e,zero_smul,smul_zero,smul_zero]

lemma parity_word (U : GaugeField (N*2)) (x : Fin k → Lattice N) (l : Fin k → Field) :
    subst (-1 : FieldOp N) (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod =
      (∏ j, fieldParity (l j)) •
       (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons,map_mul,parity_row Z p,
      ih (fun j => x j.succ) (fun j => l j.succ),Fin.prod_univ_succ,smul_mul_smul_comm]

theorem odd_word (U : GaugeField (N*2)) (x : Fin k → Lattice N) (l : Fin k → Field)
    (o : ∏ j, fieldParity (l j) = -1) (B : FieldOp N) :
    berezin (gaussian B * (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod) = 0 := by
  have d : det (-1 : FieldOp N) = 1 := by rw [← quarter_square,det_mul,quarter_det,one_mul]
  have e : (-1 : FieldOp N)ᵀ * B * (-1) = B := by simp
  have t := berezin_subst (-1 : FieldOp N) (gaussianOn B *
    (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod)
  rw [map_mul,gaussian_subst,e,parity_word Z p,o,mul_smul_comm,map_smul,smul_eq_mul,
    d,one_mul,neg_one_mul] at t
  change berezinOn (gaussianOn B *
    (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod) = 0
  linear_combination (-1/2:ℂ)*t

theorem odd_smeared (a : ℝ) (l : Fin k → Field) (o : ∏ j, fieldParity (l j) = -1)
    (f : (Fin k → Space) → ℂ) (U : GaugeField (N*2)) (B : FieldOp N) :
    berezin (gaussian B * smearedFields N a Z l f U) = 0 := by
  simp only [smearedFields,Finset.mul_sum,map_sum,mul_smul_comm,map_smul,
    odd_word Z p U _ l o B,smul_zero,Finset.sum_const_zero]

theorem odd_correlation {c : SU2 → ℝ} (hc : IsCutoff c) (a β : ℝ)
    (l : Fin k → Field) (o : ∏ j, fieldParity (l j) = -1) (f : (Fin k → Space) → ℂ) :
    latticeCorrelation (N:=N) a β c Z l f = 0 := by
  rw [← smeared_expectation a Z l f hc β,expectation]
  apply div_eq_zero_iff.mpr
  left
  unfold latticeIntegral
  simp only [odd_smeared Z p a l o f,mul_zero,integral_zero]

end
end Paper.Axial
