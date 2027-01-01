import ActualPaperSameReadNormalizedColumnBound432
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Same-read normalized-column history (Packet211). At each actual
stage the two born arrays use the same low read and their own right
normalizations. All row/zero-reading and inverse estimates are explicit;
no actual physical arrays are manufactured. Metric is Euclidean operator
norm only; the physical weighted profile needs its own rebind. -/
namespace Paper
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
noncomputable section

theorem actualPaperSameReadBackwardProduct432
    (d c:ℕ→ℝ)(k:ℕ)(hc:∀i,0≤c i)
    (h:∀i<k,d i≤c i*d (i+1)):
    d 0≤(∏i∈Finset.range k,c i)*d k:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    have h0:=ih (fun i hi=>h i (Nat.lt_trans hi (Nat.lt_succ_self k)))
    have hk:=h k (Nat.lt_succ_self k)
    have hp:0≤∏i∈Finset.range k,c i:=Finset.prod_nonneg fun i _=>hc i
    rw [Finset.prod_range_succ]
    exact h0.trans ((mul_le_mul_of_nonneg_left hk hp).trans (le_of_eq (by ring)))

theorem actualPaperSameReadNormalizedColumnHistory432
    {I:ℕ→Type*}{J:Type*}[∀i,Fintype (I i)][∀i,DecidableEq (I i)][Fintype J][DecidableEq J]
    (P:∀i,Matrix J (I i) ℂ)(Bf Bc:∀i,Matrix (I i) J ℂ)(Af Ac:ℕ→Matrix J J ℂ)
    (a b c p:ℕ→ℝ)(k:ℕ)(ha:∀i,0≤a i)(hb:∀i,0≤b i)(hc:∀i,0≤c i)(hp:∀i,0≤p i)
    (hfr:∀i<k,(P i*Bf i)*Af i=1)(hcl:∀i<k,Ac i*(P i*Bc i)=1)
    (hB:∀i<k,‖Bf i-Bc i‖≤a i*‖Bf (i+1)*Af (i+1)-Bc (i+1)*Ac (i+1)‖)
    (hAf:∀i<k,‖Af i‖≤b i)(hDc:∀i<k,‖Bc i*Ac i‖≤c i)(hP:∀i<k,‖P i‖≤p i):
    ‖Bf 0*Af 0-Bc 0*Ac 0‖≤
      (∏i∈Finset.range k,(1+c i*p i)*a i*b i)*‖Bf k*Af k-Bc k*Ac k‖:=by
  apply actualPaperSameReadBackwardProduct432
    (fun i=>‖Bf i*Af i-Bc i*Ac i‖) (fun i=>(1+c i*p i)*a i*b i) k
  · intro i
    exact mul_nonneg (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (hc i) (hp i))) (ha i)) (hb i)
  · intro i hi
    exact actualPaperSameReadNormalizedColumnPrice432 (P i) (Bf i) (Bc i) (Af i) (Ac i)
      (hfr i hi) (hcl i hi) (a i) (b i) (c i) (p i) _ (ha i) (hb i) (hc i) (hp i)
      (norm_nonneg _) (hB i hi) (hAf i hi) (hDc i hi) (hP i hi)

end
end Paper
#print axioms Paper.actualPaperSameReadBackwardProduct432
#print axioms Paper.actualPaperSameReadNormalizedColumnHistory432
