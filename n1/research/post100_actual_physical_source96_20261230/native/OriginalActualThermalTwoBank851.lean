import OriginalActualThermalWeightedOwnerAssembly851
import Mathlib.Tactic.Ring

/-! Two thermal banks on the SAME original joined conditional innovation.
The outward mean is propagated separately for the two bank names; only
the shared current innovation gets the factor two. -/
namespace XuGap.ActualThermalTwoBank851
open ActualThermalGlobalOwnerContraction851 ActualThermalWeightedInnovation851 ActualThermalWeightedOwnerAssembly851
open scoped BigOperators Matrix
noncomputable section
variable {I J O:Type} [Fintype I] [Fintype J] [Fintype O]
 [DecidableEq I] [DecidableEq J] [DecidableEq O]
variable {K:O→Type} [∀ o,Fintype (K o)] [∀ o,DecidableEq (K o)]

theorem assembledQ_nonneg (owner:I→O)(marker:I→Bool)(w:O→I→ℝ)
    (T:(o:O)→Matrix I (K o) ℝ)(B:(o:O)→Matrix (K o) (K o) ℝ)
    (hBs:∀ o,(B o).transpose=B o)
    (hB:∀ o,B o*((weightedZ (w o) (T o)).transpose*weightedZ (w o) (T o))=1)
    (x:I→ℝ):0≤quad (assembledQ owner marker w T B) x:=by
  rw [←quad_parts owner _ (assembledQ_block owner marker w T B) x]
  apply Finset.sum_nonneg
  intro o _
  rw [quad_owner_exact]
  let G:=ownerMarker owner marker o
  let P:=weightedP (w o) (T o) (B o)
  let v:=ownerPart owner o x
  change 0≤dprod v (innovation G P*ᵥv)
  have hGs:G.transpose=G:=ownerMarker_symm owner marker o
  have hPs:P.transpose=P:=weightedP_symm (w o) (T o) (B o) (hBs o)
  have hPi:P*P=P:=weightedP_idem (w o) (T o) (B o) (hB o)
  unfold innovation
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,dot_adj G v,hGs,←projection_sq P hPs hPi]
  exact sqn_nonneg _

omit [DecidableEq I] in
theorem quad_parallelogram (Q:Matrix I I ℝ)(x y:I→ℝ):
    quad Q (x+y)+quad Q (x-y)=2*quad Q x+2*quad Q y:=by
  unfold quad
  simp only [Pi.add_apply,Pi.sub_apply,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq I] in
theorem shared_innovation_two (Q:Matrix I I ℝ)(hQ:∀ x,0≤quad Q x)(x y:I→ℝ):
    quad Q (x+y)≤2*quad Q x+2*quad Q y:=by
  linarith only [quad_parallelogram Q x y,hQ (x-y)]

/-- Actual weighted selected owner assembly, not two independently normalized
conditional laws. Each bank pays only its own outgoing mean norm. -/
theorem actual_shared_two_bank (owner:I→O)(outOwner:J→Option O)(marker:I→Bool)(w:O→I→ℝ)
    (T:(o:O)→Matrix I (K o) ℝ)(B:(o:O)→Matrix (K o) (K o) ℝ)
    (A:O→Matrix I J ℝ)
    (hw:∀ o i,0≤w o i ∧ w o i≤1)
    (hBs:∀ o,(B o).transpose=B o)
    (hB:∀ o,B o*((weightedZ (w o) (T o)).transpose*weightedZ (w o) (T o))=1)
    (hA:∀ o,(A o).transpose*A o=Matrix.diagonal (outputWeight outOwner o))
    (x y:I→ℝ):
    quad (assembledQ owner marker w T B) (x+y)+
      2*outSq (assembledM owner marker w T B A) x+
      2*outSq (assembledM owner marker w T B A) y≤2*(sqNorm x+sqNorm y):=by
  have hx:=actual_weighted_owner_assembly owner outOwner marker w T B A hw hBs hB hA x
  have hy:=actual_weighted_owner_assembly owner outOwner marker w T B A hw hBs hB hA y
  have hxy:=shared_innovation_two (assembledQ owner marker w T B)
    (assembledQ_nonneg owner marker w T B hBs hB) x y
  linarith only [hx,hy,hxy]
/-- Chronological invariant for the two named banks. Birth mass is entered once;
the factor two applies to innovations, not a new stagewise mean inflation.
The outgoing rows must be the same physical bank responses from the actual
joined model. A stop may discharge a bank before its next birth. -/
theorem chronological_two_bank_budget (v a b : ℕ→ℝ) (N:ℕ)
    (h:∀ i<N,v i+2*a (i+1)≤2*a i+2*b i) :
    (∑ i∈Finset.range N,v i)+2*a N ≤ 2*a 0+2*(∑ i∈Finset.range N,b i):=by
  induction N with
  | zero => simp
  | succ N ih =>
    have hh:=ih (fun i hi=>h i (Nat.lt_succ_of_lt hi))
    have hs:=h N (Nat.lt_succ_self N)
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    linarith only [hh,hs]

/-- Same-bank invariant on a fixed external vector. This is the pointwise
quadratic form of K_C + 2*qbar D_C D_C* ≤ 2*qbar I. The physical mean is
not multiplied by qeff. -/
theorem actual_bank_invariant_step (owner:I→O)(outOwner:J→Option O)(marker:I→Bool)(w:O→I→ℝ)
    (T:(o:O)→Matrix I (K o) ℝ)(B:(o:O)→Matrix (K o) (K o) ℝ)
    (A:O→Matrix I J ℝ)
    (hw:∀ o i,0≤w o i ∧ w o i≤1)
    (hBs:∀ o,(B o).transpose=B o)
    (hB:∀ o,B o*((weightedZ (w o) (T o)).transpose*weightedZ (w o) (T o))=1)
    (hA:∀ o,(A o).transpose*A o=Matrix.diagonal (outputWeight outOwner o))
    (x:I→ℝ)(old qeff qbar cap:ℝ)(hq:0≤qbar)(heff:qeff≤qbar)
    (hOld:old+2*qbar*sqNorm x≤cap):
    (old+2*qeff*quad (assembledQ owner marker w T B) x)+
       2*qbar*outSq (assembledM owner marker w T B A) x≤cap:=by
  have hQ:=assembledQ_nonneg owner marker w T B hBs hB x
  have hC:=actual_weighted_owner_assembly owner outOwner marker w T B A hw hBs hB hA x
  have hstep:=mul_le_mul_of_nonneg_left hC (show 0≤2*qbar by positivity)
  have hqstep:=mul_le_mul_of_nonneg_right heff hQ
  nlinarith only [hOld,hstep,hqstep]
end
end XuGap.ActualThermalTwoBank851
#print axioms XuGap.ActualThermalTwoBank851.actual_bank_invariant_step
#print axioms XuGap.ActualThermalTwoBank851.chronological_two_bank_budget
#print axioms XuGap.ActualThermalTwoBank851.assembledQ_nonneg
#print axioms XuGap.ActualThermalTwoBank851.quad_parallelogram
#print axioms XuGap.ActualThermalTwoBank851.actual_shared_two_bank
