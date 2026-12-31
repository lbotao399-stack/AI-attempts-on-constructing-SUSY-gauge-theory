import Step05ActualBareHybridProjectionWeightRebind432
import Mathlib.Tactic

/-! Actual finite ordered grouped bare power labels. Every original
intermediate spin site and terminal Unit retained. Full primitive
hull weight per factor; no color expansion until actual scalar read.
This is the exact row/column geometric power bound, before any
infinite projection series or physical source cutoff. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Paper Step17Source.Occupied.HardTwo
open Matrix
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {N:ℕ+}

def actualBareEncoderSpinBlock432 (A:Paper.FieldOp N)(i j:SpinSite N):ActualColorBlock:=
  fun c d=>A (i.1,i.2,c) (j.1,j.2,d)

noncomputable instance actualBarePowerLabelFinite432 (n:ℕ)(i j:SpinSite N):
    Fintype (ActualBarePowerLabel432 N n i j):=by
  induction n generalizing i j with
  | zero=>change Fintype Unit;infer_instance
  | succ n ih=>
    change Fintype (Σ l:SpinSite N,Unit×ActualBarePowerLabel432 N n l j)
    letI:∀l:SpinSite N,Fintype (ActualBarePowerLabel432 N n l j):=fun l=>ih l j
    infer_instance

theorem actualBarePowerLabelRow432 (A:Paper.FieldOp N)(w r:ℝ)(hw:0≤w)(hr:0≤r)
    (hrow:∀i:SpinSite N,∑j:SpinSite N,w*‖actualBareEncoderSpinBlock432 A i j‖≤r)
    (n:ℕ)(i:SpinSite N):
    ∑j:SpinSite N,∑p:ActualBarePowerLabel432 N n i j,
       w^n*‖actualBarePowerLabelValue432 A n i j p‖≤r^n:=by
  classical
  induction n generalizing i with
  | zero=>
    simp [ActualBarePowerLabel432,actualBarePowerLabelValue432,Matrix.one_apply]
  | succ n ih=>
    calc
      _≤∑j:SpinSite N,∑p:ActualBarePowerLabel432 N (n+1) i j,
        (w*‖actualBareEncoderSpinBlock432 A i p.1‖)*
        (w^n*‖actualBarePowerLabelValue432 A n p.1 j p.2.2‖):=by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro p _
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (mul_nonneg hw (pow_nonneg hw _))).trans_eq (by ring)
      _=∑l:SpinSite N,(w*‖actualBareEncoderSpinBlock432 A i l‖)*
        (∑j:SpinSite N,∑p:ActualBarePowerLabel432 N n l j,
          w^n*‖actualBarePowerLabelValue432 A n l j p‖):=by
        simp_rw [ActualBarePowerLabel432,Fintype.sum_sigma,Fintype.sum_prod_type,Finset.sum_unit,
          Finset.mul_sum]
        rw [Finset.sum_comm]
      _≤∑l:SpinSite N,(w*‖actualBareEncoderSpinBlock432 A i l‖)*r^n:=
        Finset.sum_le_sum (fun l _=>mul_le_mul_of_nonneg_left (ih l) (mul_nonneg hw (norm_nonneg _)))
      _≤_:=by
        rw [←Finset.sum_mul,pow_succ']
        exact mul_le_mul_of_nonneg_right (hrow i) (pow_nonneg hr _)

theorem actualBarePowerLabelCol432 (A:Paper.FieldOp N)(w r:ℝ)(hw:0≤w)(hr:0≤r)
    (hcol:∀j:SpinSite N,∑i:SpinSite N,w*‖actualBareEncoderSpinBlock432 A i j‖≤r)
    (n:ℕ)(j:SpinSite N):
    ∑i:SpinSite N,∑p:ActualBarePowerLabel432 N n i j,
       w^n*‖actualBarePowerLabelValue432 A n i j p‖≤r^n:=by
  classical
  induction n with
  | zero=>
    simp [ActualBarePowerLabel432,actualBarePowerLabelValue432,Matrix.one_apply]
  | succ n ih=>
    calc
      _≤∑i:SpinSite N,∑p:ActualBarePowerLabel432 N (n+1) i j,
        (w*‖actualBareEncoderSpinBlock432 A i p.1‖)*
        (w^n*‖actualBarePowerLabelValue432 A n p.1 j p.2.2‖):=by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro p _
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (mul_nonneg hw (pow_nonneg hw _))).trans_eq (by ring)
      _=∑l:SpinSite N, (∑i:SpinSite N,w*‖actualBareEncoderSpinBlock432 A i l‖)*
        (∑p:ActualBarePowerLabel432 N n l j,w^n*‖actualBarePowerLabelValue432 A n l j p‖):=by
        simp_rw [ActualBarePowerLabel432,Fintype.sum_sigma,Fintype.sum_prod_type,Finset.sum_unit]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul,Finset.mul_sum]
      _≤∑l:SpinSite N,r*(∑p:ActualBarePowerLabel432 N n l j,w^n*‖actualBarePowerLabelValue432 A n l j p‖):=
        Finset.sum_le_sum (fun l _=>mul_le_mul_of_nonneg_right (hcol l)
          (Finset.sum_nonneg (fun _ _=>mul_nonneg (pow_nonneg hw _) (norm_nonneg _))))
      _≤_:=by
        rw [←Finset.mul_sum,pow_succ']
        exact mul_le_mul_of_nonneg_left ih hr

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBarePowerLabelRow432
#print axioms Step17Source.Occupied.Marked.actualBarePowerLabelCol432
