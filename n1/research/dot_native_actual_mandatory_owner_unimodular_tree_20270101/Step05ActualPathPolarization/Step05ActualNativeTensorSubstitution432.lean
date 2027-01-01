import Step05ActualNativeRectangularWeightedAdd432
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact finite rooted tensor substitution by the same weighted
linear physical kernel in every numbered external slot. The
price is row mass times B^k, with repeated labels kept as
separate numbered slots. No new tensor or inverse assumption. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
variable {X R I J:Type}[PseudoMetricSpace X][Fintype I][Fintype J]

def rawTopNativeTensorSubst432 {k:ℕ}(T:R→(Fin k→I)→ℝ)(A:Matrix I J ℝ)(r:R)(j:Fin k→J):ℝ:=
  ∑i:(Fin k→I),T r i*∏s:Fin k,A (i s) (j s)

def rawTopNativeTensorRootWeight432 {k:ℕ}(r0:R→X)(i0:I→X)(ρ:ℝ)(T:R→(Fin k→I)→ℝ)(r:R)(i:Fin k→I):ℝ:=
  |T r i| *∏s:Fin k,Real.exp (ρ*dist (r0 r) (i0 (i s)))

theorem rawTopNativeTensorSubstPointwise432 {k:ℕ}(r0:R→X)(i0:I→X)(j0:J→X)
    (ρ:ℝ)(hρ:0≤ρ)(T:R→(Fin k→I)→ℝ)(A:Matrix I J ℝ)(r:R)(j:Fin k→J):
    rawTopNativeTensorRootWeight432 r0 j0 ρ (rawTopNativeTensorSubst432 T A) r j≤
      ∑i:(Fin k→I),rawTopNativeTensorRootWeight432 r0 i0 ρ T r i*
        ∏s:Fin k,rawTopNativeRectWeight432 i0 j0 ρ A (i s) (j s):=by
  classical
  unfold rawTopNativeTensorRootWeight432 rawTopNativeTensorSubst432
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (Finset.prod_nonneg fun _ _=>Real.exp_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,Finset.abs_prod]
  let w:=fun s:Fin k=>Real.exp (ρ*dist (r0 r) (j0 (j s)))
  let v:=fun s:Fin k=>Real.exp (ρ*dist (r0 r) (i0 (i s)))
  let u:=fun s:Fin k=>Real.exp (ρ*dist (i0 (i s)) (j0 (j s)))
  have he(s:Fin k):w s≤v s*u s:=by
    unfold w v u
    rw [←Real.exp_add,←mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hρ)
  have hp:∏s,w s≤∏s,v s*u s:=Finset.prod_le_prod (fun _ _=>Real.exp_nonneg _) (fun s _=>he s)
  rw [Finset.prod_mul_distrib] at hp
  -- The same numbered input product accompanies every exponential weight.
  have hN:0≤|T r i| *(∏s:Fin k,|A (i s) (j s)|):=by positivity
  have hh:=mul_le_mul_of_nonneg_left hp hN
  unfold rawTopNativeRectWeight432
  rw [Finset.prod_mul_distrib]
  change |T r i| *(∏s,|A (i s) (j s)|)*(∏s,w s)≤
      |T r i| *(∏s,v s)*((∏s,u s)*(∏s,|A (i s) (j s)|))
  exact hh.trans_eq (by ring)

theorem rawTopNativeTensorSubstRootCap432{k:ℕ}(r0:R→X)(i0:I→X)(j0:J→X)
    (ρ:ℝ)(hρ:0≤ρ)(T:R→(Fin k→I)→ℝ)(A:Matrix I J ℝ)(B C:ℝ)(hB:0≤B)
    (hT:∀r,∑i:(Fin k→I),rawTopNativeTensorRootWeight432 r0 i0 ρ T r i≤C)
    (hA:∀i,∑j:J,rawTopNativeRectWeight432 i0 j0 ρ A i j≤B):
    ∀r,∑j:(Fin k→J),rawTopNativeTensorRootWeight432 r0 j0 ρ (rawTopNativeTensorSubst432 T A) r j≤C*B^k:=by
  classical
  intro r
  refine (Finset.sum_le_sum (fun j _=>rawTopNativeTensorSubstPointwise432 r0 i0 j0 ρ hρ T A r j)).trans ?_
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,←Fintype.prod_sum]
  have hb(i:Fin k→I):∏s:Fin k,(∑j:J,rawTopNativeRectWeight432 i0 j0 ρ A (i s) j)≤B^k:=by
    calc
      _≤∏s:Fin k,B:=Finset.prod_le_prod
        (fun s _=>Finset.sum_nonneg (fun j _=>by unfold rawTopNativeRectWeight432;positivity))
        (fun s _=>hA (i s))
      _=_:=by simp
  have hpos(i:Fin k→I):0≤rawTopNativeTensorRootWeight432 r0 i0 ρ T r i:=by
    unfold rawTopNativeTensorRootWeight432
    positivity
  refine (Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hb i) (hpos i))).trans ?_
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hT r) (pow_nonneg hB _)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorSubstRootCap432
