import Paper.Grassmann
import ChargeLimit.Signs

/-! Exact fermionic parity before taking a scaling limit.
The Gaussian may be singular and the gauge measure need not be
strictly positive. All signs refer to the article's orientation. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Finite
open Physical

variable {N : ℕ+}

def flip (N : ℕ+) := Paper.subst (-1 : FieldOp N)

theorem flip_gluino (p : Component N) : flip N (gluino p) = -gluino p := by
  change Paper.subst _ (gen p) = -gen p
  rw [subst_gen]
  simp [Matrix.one_apply]

theorem flip_gaussian (B : FieldOp N) : flip N (gaussian B) = gaussian B := by
  change Paper.subst _ (gaussianOn B) = gaussianOn B
  rw [gaussian_subst]
  simp

theorem flip_berezin (X : Grassmann N) : berezin (flip N X) = berezin X := by
  have he : Even (Fintype.card (Component N)) := by
    simp only [Component,Fintype.card_prod,Fintype.card_fin]
    exact (show Even (4*3:ℕ) by decide).mul_left _
  change berezinOn (Paper.subst _ X) = berezinOn X
  rw [berezin_subst,det_neg,det_one,he.neg_one_pow,one_mul,one_mul]

theorem flip_field (x : Lattice N) (U : GaugeField (N*2)) (l : Paper.Field) :
    flip N (latticeField x U l) = sign (parity l) • latticeField x U l := by
  cases l
  · simp only [latticeField,map_sub,map_sum,map_smul,map_mul,flip_gluino,neg_mul_neg,
      map_nsmul,map_one,parity,sign,Bool.false_eq_true,ite_false,one_smul]
  · simp [latticeField,parity,sign,map_smul,map_sum,flip_gluino]

def mixed (Z : Matrix Paper.Field Paper.Field ℂ) (x : Lattice N)
    (U : GaugeField (N*2)) (l : Paper.Field) : Grassmann N :=
  ∑ m, Z l m • latticeField x U m

def Graded (Z : Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ l m, ¬ (l.fermionic ↔ m.fermionic) → Z l m = 0

variable {Z : Matrix Paper.Field Paper.Field ℂ}

theorem flip_mixed (h : Graded Z) (x : Lattice N) (U : GaugeField (N*2)) (l : Paper.Field) :
    flip N (mixed Z x U l) = sign (parity l) • mixed Z x U l := by
  rw [mixed,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases he : l.fermionic ↔ m.fermionic
  · have eq : parity l = parity m := by
      cases l <;> cases m <;> simp_all [Paper.Field.fermionic,parity]
    rw [map_smul,flip_field,eq,smul_comm]
  rw [h _ _ he,zero_smul,map_zero,smul_zero]

lemma scalar_prod {k : ℕ} {A B : Fin k → Grassmann N} {p : Fin k → ℂ}
    (e : ∀ i, A i = p i • B i) :
    (List.ofFn A).prod = (∏ i, p i) • (List.ofFn B).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,Fin.prod_univ_succ,e]
    rw [ih (B:=fun i => B i.succ) (p:=fun i => p i.succ) (fun i => e i.succ),
      smul_mul_smul_comm]

end ChargeLimit.Finite
