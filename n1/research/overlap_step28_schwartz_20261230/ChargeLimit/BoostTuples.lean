import ChargeLimit.BoostLabels
import ChargeLimit.WordDistribution

/-! The action on a word is a finite tensor product on its labels.
This includes the empty word. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Wedge
open Physical Frames CoreDomain Ordered Tubes
variable {k : ℕ}

def weight (t : ℂ) (l m : Fin k → Paper.Field) : ℂ :=
  ∏ i, label t (l i) (m i)

lemma weight_analytic (l m : Fin k → Paper.Field) :
    Differentiable ℂ fun t => weight t l m :=
  Differentiable.fun_finsetProd (f:=fun i t => label t (l i) (m i))
    (fun _ _ => label_analytic _ _)

def factor (b : Bool) (l : Fin k → Paper.Field) : ℂ := ∏ i, unit b (l i)

lemma factor_norm (b : Bool) (l : Fin k → Paper.Field) : ‖factor b l‖ = 1 := by
  simp [factor,norm_prod,unit_norm]

lemma collapse (b : Bool) (l : Fin k → Paper.Field) (g : (Fin k → Paper.Field) → ℂ) :
    ∑ m, weight (quarter b) l m * g m = factor b l * g (reflect ∘ l) := by
  rw [Finset.sum_eq_single (reflect ∘ l)]
  · simp [weight,label_quarter,factor]
  · intro m _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    change m i ≠ reflect (l i) at hi
    have he : label (quarter b) (l i) (m i) = 0 := by rw [label_quarter,if_neg hi]
    rw [weight,Finset.prod_eq_zero (Finset.mem_univ i) he,zero_mul]
  · simp

def pushTuple (t : ℝ) (f : Fin k → Test) : Fin k → Test :=
  fun i => push 0 (boost t) (f i)

lemma pushTuple_apply (t : ℝ) (f : Fin k → Test) (i : Fin k) (x : X) :
    pushTuple t f i x = f i (L (boost (-t)) x) := by
  have h := push_eval 0 (boost t) (f i) (L (boost (-t)) x)
  change push 0 (boost t) (f i) (0 + L (boost t) (L (boost (-t)) x)) = _ at h
  rw [zero_add,boost_neg,inverse'] at h
  rw [pushTuple,boost_neg]
  exact h

lemma tuple_head (l : Fin (k+1) → Paper.Field) (f : Fin (k+1) → Test) :
    tuple l f = (l 0,f 0) :: tuple (fun i : Fin k => l i.succ) (fun i => f i.succ) := by
  simp [tuple,List.ofFn_succ]

variable {T : QuantumTheory}

lemma tuple_action (V : Kinematics T) (t : ℝ) (l : Fin k → Paper.Field) (f : Fin k → Test) :
    act V 0 (boost t) (vec V (tuple l f)) =
      ∑ m, weight t l m • vec V (tuple m (pushTuple t f)) := by
  induction k with
  | zero =>
    simp [weight,tuple,vec,product,fixed]
  | succ k ih =>
    let l' (i : Fin k) := l i.succ
    let f' (i : Fin k) := f i.succ
    rw [tuple_head,← (Fin.consEquiv (fun _ : Fin (k+1) => Paper.Field)).sum_comp,
      Fintype.sum_prod_type]
    change act V _ _ (T.field (l 0) (f 0) (vec V (tuple l' f'))) = _
    rw [covariance_D,ih l' f']
    apply Finset.sum_congr rfl
    intro j _
    rw [map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_smul,smul_smul,weight,weight,Fin.prod_univ_succ,tuple_head]
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,label_real]
    rfl

end ChargeLimit.Wedge
