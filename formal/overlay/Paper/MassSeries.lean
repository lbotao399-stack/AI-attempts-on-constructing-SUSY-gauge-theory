import Paper.PairSource

/-! # The full mass polynomial is a probability generating function

At fixed regular transport the coefficient of m^k is the nonnegative
weight of k selected spin pairs. At m=1 their sum is one. At m=0 the
empty subset has exactly the oriented massless vacuum weight. -/

namespace Paper.PairFlip
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
variable (e : ι × Bool ≃ n)

lemma expansion (s : Finset ι) (m : ℂ) (hm : 1-m ≠ 0) :
    (∑ t ∈ s.powerset, m^t.card • term e t) =
    (1-m)^s.card • gaussianOn ((m/(1-m)) • (pairing e * mask e s)) := by
  induction s using Finset.induction_on with
  | empty => simp [term_empty,mask_empty,empty]
  | @insert i s hi ih =>
    rw [Finset.sum_powerset_insert hi,Finset.card_insert_of_notMem hi,mask_insert e hi,
      Matrix.mul_add,smul_add,Berezin.gaussian_add,single]
    have b : (∑ t ∈ s.powerset, m^(insert i t).card • term e (insert i t)) =
        m • ((pair e i-1) * ∑ t ∈ s.powerset, m^t.card • term e t) := by
      rw [Finset.mul_sum,Finset.smul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have n : i ∉ t := fun h => hi (Finset.mem_powerset.mp ht h)
      rw [term_insert e n,Finset.card_insert_of_notMem n,pow_succ',mul_smul_comm,smul_smul]
    rw [b,ih]
    have p (X : Grass n) :
        X + m • ((pair e i-1) * X) = (1-m) • ((1+(m/(1-m)) • pair e i)*X) := by
      rw [sub_mul,one_mul,add_mul,one_mul,smul_mul_assoc,smul_add,smul_smul,
        mul_div_cancel₀ _ hm,smul_sub,sub_smul,one_smul]
      abel
    rw [p,pow_succ',← smul_smul,mul_smul_comm]

omit [Fintype n] [DecidableEq n] in
lemma pf_scale (M : Matrix n n ℂ) (r : ℂ) :
    pfaffian e (r • M)=r^(Fintype.card ι) * pfaffian e M := by
  rw [pfaffian,pfaffian,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ]
  ring

variable {N : ℕ+}
variable (cut : Lattice N) (U : GaugeField N)

private lemma away (m : ℝ) (hm : m ≠ 1) :
    (∑ s ∈ (Finset.univ : Finset (Pair N)).powerset, (m:ℂ)^s.card * coefficient cut U s) =
      gluinoIntegral cut U m 0 := by
  let D := overlap cut U
  let C := onSpin (N:=N) chargeConj
  let K := D + ((m:ℂ)/(1-m)) • (1:FieldOp N)
  have h : (1:ℂ)-m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm.symm)
  have k : (1-(m:ℂ)) • K = massive cut U m := by
    rw [show K=D+_ from rfl,smul_add,smul_smul,mul_div_cancel₀ _ h,add_comm,massive,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.coe_smul,Complex.coe_smul]
  let F := berezin ∘ₗ (LinearMap.mulLeft ℂ (gaussian (C*D)))
  calc
    _ = F (∑ s ∈ (Finset.univ : Finset (Pair N)).powerset, (m:ℂ)^s.card • term (pairs N) s)
          / massIntegral N := by
      simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_div,mul_div_assoc]
      rfl
    _ = (1-m:ℂ)^Fintype.card (Pair N) *
          (berezin (gaussian (C*K))/massIntegral N) := by
      rw [expansion _ _ _ h,mask_all,← charge_pairing,Matrix.mul_one,map_smul,smul_eq_mul,
        mul_div_assoc,Finset.card_univ]
      change _ * (berezin (gaussianOn (C*D) * gaussianOn (((m:ℂ)/(1-m)) • C)) / _) = _
      rw [← Berezin.gaussian_add]
      have e : C*K=C*D+((m:ℂ)/(1-m)) • C := by
        unfold K
        rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one]
      rw [e]
      rfl
    _ = _ := by
      unfold C
      rw [Majorana.normalize,← mul_div_assoc,← pf_scale,← Matrix.mul_smul,k,gluinoIntegral,add_zero]

/-- All real masses, including the normalization point and the singular endpoint. -/
theorem generating (m : ℝ) :
    (∑ s ∈ (Finset.univ : Finset (Pair N)).powerset, (m:ℂ)^s.card * coefficient cut U s) =
      gluinoIntegral cut U m 0 := by
  have c : Continuous fun t : ℝ =>
      ∑ s ∈ (Finset.univ : Finset (Pair N)).powerset, (t:ℂ)^s.card * coefficient cut U s :=
    continuous_finsetSum _ fun s _ => (Complex.continuous_ofReal.pow _).mul continuous_const
  exact congrFun (Continuous.ext_on (dense_compl_singleton (1:ℝ)) c (gluino_continuous cut U 0)
    (fun t ht => away cut U t ht)) m

theorem total :
    (∑ s ∈ (Finset.univ : Finset (Pair N)).powerset, coefficient cut U s) = 1 := by
  simpa [gluinoIntegral,massive_one,div_self charge_ne] using generating cut U 1

theorem vacuum : coefficient cut U ∅ = gluinoIntegral cut U 0 0 := by
  rw [coefficient,term_empty,mul_one,Majorana.normalize,gluinoIntegral,massless,add_zero]

theorem at_most_one (h : Regular U) (s : Finset (Pair N)) : coefficient cut U s ≤ 1 := by
  rw [← total cut U]
  exact Finset.single_le_sum (f:=coefficient cut U) (fun t _ => positive_term cut U h t)
    (Finset.mem_powerset.mpr (Finset.subset_univ _))

end
end Paper.PairFlip
