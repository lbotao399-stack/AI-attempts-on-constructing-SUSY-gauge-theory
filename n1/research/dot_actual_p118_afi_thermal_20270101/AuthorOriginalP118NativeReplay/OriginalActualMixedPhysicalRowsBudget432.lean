import OriginalActualMixedPhysicalRowsWeighted432
import Mathlib.Tactic
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualMixedPhysicalRowsBudget432
open Sprint19 ActualFullGramWeighted851 ActualPrincipalPathPower851
 OriginalActualMixedPhysicalRows432 OriginalActualMixedPhysicalRowsWeighted432
variable {M : Type*}
theorem splitSum_mono (F H:List M→List M→ℝ) (S:List (List M×List M))
    (h:∀p∈S,F p.1 p.2≤H p.1 p.2):splitSum F S≤splitSum H S:=by
  induction S with
  | nil=>rfl
  | cons p S ih=>
    exact add_le_add (h p List.mem_cons_self) (ih fun q hq=>h q (List.mem_cons_of_mem _ hq))

theorem splitSum_abs (F:List M→List M→ℝ) (S:List (List M×List M)):
    |splitSum F S|≤splitSum (fun u v=>|F u v|) S:=by
  induction S with
  | nil=>simp [splitSum]
  | cons p S ih=>
    change |F p.1 p.2+splitSum F S|≤|F p.1 p.2|+splitSum (fun u v=>|F u v|) S
    exact (abs_add_le _ _).trans (add_le_add (le_refl _) ih)

theorem splitSum_scale (F:List M→List M→ℝ) (S:List (List M×List M)) (a:ℝ):
    splitSum (fun u v=>a*F u v) S=a*splitSum F S:=by
  induction S with
  | nil=>simp [splitSum]
  | cons p S ih=>
    change a*F p.1 p.2+splitSum (fun u v=>a*F u v) S=a*(F p.1 p.2+splitSum F S)
    rw [ih,mul_add]

theorem sum_splitSum {X:Type*} [Fintype X] (F:X→List M→List M→ℝ)
    (S:List (List M×List M)):
    (∑ x:X,splitSum (F x) S)=splitSum (fun u v=>∑x:X,F x u v) S:=by
  induction S with
  | nil=>simp [splitSum]
  | cons p S ih=>
    change (∑x:X,(F x p.1 p.2+splitSum (F x) S))=(∑x:X,F x p.1 p.2)+splitSum (fun u v=>∑x:X,F x u v) S
    rw [Finset.sum_add_distrib,ih]

variable {I G R:Type} [Fintype G] [DecidableEq G] [Fintype R]
theorem actual_mixed_row_budget (w:Windows I G) (F:List M→Rows G R)
    (a:R→G) (d:G→G→ℝ) (ρ:ℝ) (τ:G→ℝ) (l:List M) (hl:l≠[])
    (μ:R→G→ℝ) (Br Bc:List M→ℝ) (hρ:0≤ρ) (hτ:∀x,0<τ x)
    (hμ:∀r x,0≤μ r x) (hBr:∀u,0≤Br u)
    (htri:∀x y r,d x y≤d (a r) x+d (a r) y)
    (htransfer:∀r x,τ (a r)^l.length≤τ x^l.length*μ r x)
    (hrow:∀u r,∑y:G,mixedNormalizedPath w F a d ρ τ u r y≤Br u)
    (hcol:∀u x,∑r:R,μ r x*mixedNormalizedPath w F a d ρ τ u r x≤Bc u)
    (x:G):
    ∑y:G,weightAbs d ρ (mixedGram w F l) x y≤
      τ x^l.length*splitSum (fun u v=>Bc u*Br v) (splitMarks l):=by
  let N:=mixedNormalizedPath w F a d ρ τ
  let S:=splitMarks l
  have hN:∀u r x,0≤N u r x:=fun u r x=>mixedNormalizedPath_nonneg w F a d ρ τ hτ u r x
  have hp (y:G):weightAbs d ρ (mixedGram w F l) x y≤
      τ x^l.length*(∑r:R,splitSum (fun u v=>μ r x*N u r x*N v r y) S):=by
    unfold weightAbs mixedGram
    simp only [hl,false_and,if_false,add_zero]
    calc
      _≤(∑r:R,|splitSum (fun u v=>w.coeff (F u) r x*w.coeff (F v) r y) S|)*Real.exp (ρ*d x y):=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_nonneg _)
      _≤(∑r:R,splitSum (fun u v=>|w.coeff (F u) r x*w.coeff (F v) r y|) S)*Real.exp (ρ*d x y):=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun r _=>splitSum_abs _ _) (Real.exp_nonneg _)
      _=∑r:R,splitSum (fun u v=>|w.coeff (F u) r x*w.coeff (F v) r y| * Real.exp (ρ*d x y)) S:=by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        simp_rw [mul_comm (abs _),splitSum_scale,mul_comm (Real.exp _)]
      _≤∑r:R,splitSum (fun u v=>τ x^l.length*(μ r x*N u r x*N v r y)) S:=by
        apply Finset.sum_le_sum
        intro r _
        apply splitSum_mono
        intro p hp
        exact literal_pair_price w F a d ρ τ l p.1 p.2 μ hρ hτ
          (splitMarks_order l p hp) htri htransfer r x y
      _=_:=by simp_rw [splitSum_scale,Finset.mul_sum]
  calc
    _≤∑y:G,τ x^l.length*(∑r:R,splitSum (fun u v=>μ r x*N u r x*N v r y) S):=
      Finset.sum_le_sum fun y _=>hp y
    _=τ x^l.length*splitSum (fun u v=>∑r:R, μ r x*N u r x*(∑y:G,N v r y)) S:=by
      rw [←Finset.mul_sum,Finset.sum_comm]
      simp_rw [sum_splitSum,←Finset.mul_sum]
    _≤τ x^l.length*splitSum (fun u v=>Bc u*Br v) S:=by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hτ x).le _)
      apply splitSum_mono
      intro p _
      calc
        _≤∑r:R,μ r x*N p.1 r x*Br p.2:=Finset.sum_le_sum fun r _=>
          mul_le_mul_of_nonneg_left (hrow p.2 r) (mul_nonneg (hμ r x) (hN p.1 r x))
        _=(∑r:R,μ r x*N p.1 r x)*Br p.2:=by rw [Finset.sum_mul]
        _≤_:=mul_le_mul_of_nonneg_right (hcol p.1 x) (hBr p.2)

omit [Fintype G] in
theorem actual_mixed_source_budget (w:Windows I G) (F:List M→Rows G R)
    (a:R→G) (d:G→G→ℝ) (ρ:ℝ) (τ:G→ℝ) (l:List M)
    (μ:R→G→ℝ) (Bc Fc:List M→ℝ) (hρ:0≤ρ) (hτ:∀x,0<τ x)
    (hd:∀x y,0≤d x y) (hFc:∀u,0≤Fc u)
    (htransfer:∀r x,τ (a r)^l.length≤τ x^l.length*μ r x)
    (hcol:∀u x,∑r:R,μ r x*mixedNormalizedPath w F a d ρ τ u r x≤Bc u)
    (x:G)
    (hf:∀u v r,w.coeff (F u) r x≠0→|(F v).f r|≤τ (a r)^v.length*Fc v):
    |mixedSource w F l x|≤τ x^l.length*splitSum (fun u v=>Bc u*Fc v) (splitMarks l):=by
  let N:=mixedNormalizedPath w F a d ρ τ
  let S:=splitMarks l
  have hN:∀u r x,0≤N u r x:=fun u r x=>mixedNormalizedPath_nonneg w F a d ρ τ hτ u r x
  have hp (u v:List M) (h:(u++v).Perm l) (r:R):
      |w.coeff (F u) r x*(F v).f r|≤τ x^l.length*(μ r x*N u r x*Fc v):=by
    have ht:=htransfer r x
    have hlen:u.length+v.length=l.length:=by simpa using h.length_eq
    by_cases hz:w.coeff (F u) r x=0
    · simp only [hz,zero_mul,abs_zero]
      unfold N mixedNormalizedPath nativeRowPath
      simp [hz]
    · rw [abs_mul]
      have hw:|w.coeff (F u) r x|≤nativeRowPath w (F u) a d ρ r x:=
        le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hρ (hd _ _)))
      calc
        _≤nativeRowPath w (F u) a d ρ r x*(τ (a r)^v.length*Fc v):=
          mul_le_mul hw (hf u v r hz) (abs_nonneg _) (nativeRowPathNonneg _ _ _ _ _ _ _)
        _=τ (a r)^l.length*(N u r x*Fc v):=by
          rw [mixedNormalizedPath_restore w F a d ρ τ hτ u r x,←hlen,pow_add]
          ring
        _≤_:= (mul_le_mul_of_nonneg_right ht (mul_nonneg (hN u r x) (hFc v))).trans_eq (by ring)
  unfold mixedSource
  calc
    _≤∑r:R,|splitSum (fun u v=>w.coeff (F u) r x*(F v).f r) S|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑r:R,splitSum (fun u v=>|w.coeff (F u) r x*(F v).f r|) S:=
      Finset.sum_le_sum fun r _=>splitSum_abs _ _
    _≤∑r:R,splitSum (fun u v=>τ x^l.length*(μ r x*N u r x*Fc v)) S:=by
      apply Finset.sum_le_sum
      intro r _
      exact splitSum_mono _ _ _ (fun p hp' =>hp p.1 p.2 (splitMarks_order l p hp') r)
    _=τ x^l.length*splitSum (fun u v=>(∑r:R,μ r x*N u r x)*Fc v) S:=by
      simp_rw [splitSum_scale,←Finset.mul_sum,sum_splitSum,Finset.sum_mul]
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hτ x).le _)
      exact splitSum_mono _ _ _ fun p _=>mul_le_mul_of_nonneg_right (hcol p.1 x) (hFc p.2)

end XuGap.OriginalActualMixedPhysicalRowsBudget432
#print axioms XuGap.OriginalActualMixedPhysicalRowsBudget432.splitSum_mono
#print axioms XuGap.OriginalActualMixedPhysicalRowsBudget432.splitSum_abs
#print axioms XuGap.OriginalActualMixedPhysicalRowsBudget432.splitSum_scale
#print axioms XuGap.OriginalActualMixedPhysicalRowsBudget432.sum_splitSum
#print axioms XuGap.OriginalActualMixedPhysicalRowsBudget432.actual_mixed_row_budget

#print axioms XuGap.OriginalActualMixedPhysicalRowsBudget432.actual_mixed_source_budget
