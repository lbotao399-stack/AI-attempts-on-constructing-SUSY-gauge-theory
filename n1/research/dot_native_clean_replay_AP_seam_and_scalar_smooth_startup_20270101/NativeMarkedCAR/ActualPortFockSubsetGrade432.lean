import ActualPortPairComplementTop432
/-! Occupation grading in a specified subset, not merely total Fock
degree. Actual put_row increments the subset count exactly for a tag in
that subset, and coupling powers preserve that increment. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped BigOperators
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n]
set_option maxHeartbeats 800000

def actualPortFockSubsetGrade432(S:Finset n)(d:ℕ)(w:Wave n):Prop:=∀t:Finset n,(t∩S).card≠d→w.ofLp t=0

theorem actualPortFockSubsetBasis432(S t:Finset n):actualPortFockSubsetGrade432 S (t∩S).card (basisKet t):=by
  intro u h
  rw [basis_apply,if_neg (fun he=>h (by rw [he]))]

theorem actualPortFockSubsetZero432(S:Finset n)(d:ℕ):actualPortFockSubsetGrade432 S d (0:Wave n):=by
  intro t h;rfl

theorem actualPortFockSubsetSMul432(S:Finset n){d:ℕ}{w:Wave n}(h:actualPortFockSubsetGrade432 S d w)(c:ℂ):actualPortFockSubsetGrade432 S d (c•w):=by
  intro t hn
  rw [WithLp.ofLp_smul,Pi.smul_apply,h t hn,smul_zero]

theorem actualPortFockSubsetSum432{ι:Type*}(S:Finset n)(d:ℕ)(I:Finset ι)(w:ι→Wave n)
    (h:∀i∈I,actualPortFockSubsetGrade432 S d (w i)):actualPortFockSubsetGrade432 S d (∑i∈I,w i):=by
  intro t ht
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi=>h i hi t ht

theorem actualPortFockSubsetPut432(S:Finset n){d:ℕ}{w:Wave n}(h:actualPortFockSubsetGrade432 S d w)(i:n):
    actualPortFockSubsetGrade432 S (d+(if i∈S then 1 else 0)) (acts (put i) w):=by
  intro t ht
  rw [put_row]
  by_cases hi:i∈t
  · rw [if_pos hi]
    have he:t.erase i∩S=(t∩S).erase i:=by ext j;simp [and_left_comm,and_comm]
    have hd:(t.erase i∩S).card≠d:=by
      rw [he]
      by_cases hs:i∈S
      · have hmem:i∈t∩S:=mem_inter.mpr ⟨hi,hs⟩
        have hcard:0<(t∩S).card:=card_pos.mpr ⟨i,hmem⟩
        rw [card_erase_of_mem hmem]
        rw [if_pos hs] at ht
        omega
      · have hmem:i∉t∩S:=fun h=>hs (mem_inter.mp h).2
        rw [erase_eq_of_notMem hmem,if_neg hs,add_zero] at *
        exact ht
    rw [h _ hd,mul_zero]
  · rw [if_neg hi]

theorem actualPortFockSubsetCoupl432(S:Finset n)(C:Op n)(e:ℕ)
    (hc:∀i j,C i j≠0→(if i∈S then 1 else 0)+(if j∈S then 1 else 0)=e)
    {d:ℕ}{w:Wave n}(h:actualPortFockSubsetGrade432 S d w):
    actualPortFockSubsetGrade432 S (d+e) (acts (coupl C) w):=by
  unfold coupl squareP
  rw [act_smul,act_sum]
  apply actualPortFockSubsetSMul432
  apply actualPortFockSubsetSum432
  intro i hi
  rw [act_sum]
  apply actualPortFockSubsetSum432
  intro j hj
  rw [act_smul]
  by_cases hn:C i j=0
  · rw [hn,zero_smul]
    exact actualPortFockSubsetZero432 S (d+e)
  · apply actualPortFockSubsetSMul432
    rw [act_mul]
    have hh:=actualPortFockSubsetPut432 S (actualPortFockSubsetPut432 S h j) i
    convert hh using 1
    have he:=hc i j hn
    omega

theorem actualPortFockSubsetCouplPow432(S:Finset n)(C:Op n)(e:ℕ)
    (hc:∀i j,C i j≠0→(if i∈S then 1 else 0)+(if j∈S then 1 else 0)=e)
    {d:ℕ}{w:Wave n}(h:actualPortFockSubsetGrade432 S d w)(k:ℕ):
    actualPortFockSubsetGrade432 S (d+k*e) (acts (coupl C^k) w):=by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',act_mul,Nat.add_mul,one_mul,←add_assoc]
    exact actualPortFockSubsetCoupl432 S C e hc ih
end
end Paper
#print axioms Paper.actualPortFockSubsetPut432
#print axioms Paper.actualPortFockSubsetCouplPow432
