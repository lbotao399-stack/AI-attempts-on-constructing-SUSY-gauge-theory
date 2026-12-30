import TwistedVacuum.PairProduct

/-! Refilling the ordered empty state gives the pair exponential in the filled-state convention. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable [NormedAlgebra ℝ A] [CompleteSpace A]
variable {I : Type}
variable {ω : A →L[ℂ] ℂ} {u v : I → A}

omit [CompleteSpace A] in
theorem Oriented.one (h : Oriented ω u v) (i : I) (T M : A)
    (hu : Commute (u i) M) (hv : Commute (v i) M) :
    ω (T * (exponential (u i) * (v i * M))) = ω (T * (exponential (v i) * M)) := by
  have hc : Commute (u i * v i) M := hu.mul_left hv
  rw [pair_nilpotent (h.up i),pair_nilpotent (h.down i),add_mul,one_mul,
    ← mul_assoc (u i),hc.eq,add_mul,one_mul,mul_add,mul_add,
    ← mul_assoc T M (u i * v i),map_add,map_add,h.refill,add_comm]

theorem Oriented.list (h : Oriented ω u v) (l : List I) (hl : l.Nodup) (T : A) :
    ω (T * (exponential (l.map u).sum * (l.map v).prod)) =
      ω (T * exponential (l.map v).sum) := by
  induction l generalizing T with
  | nil => simp [exponential,NormedSpace.exp_zero]
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    have hd : ∀ j ∈ l, i ≠ j := fun j hj e => hi (e ▸ hj)
    have huu := commute_list (v := u) (fun j hj => h.uu i j (hd j hj))
    have huv := commute_list (v := v) (fun j hj => h.uv i j (hd j hj))
    have hvv := commute_list (v := v) (fun j hj => h.vv i j (hd j hj))
    have hvu := commute_list (v := u)
      (fun j hj => (h.uv j i (hd j hj).symm).symm)
    have hc : Commute (exponential (l.map u).sum) (exponential (v i)) :=
      (hvu.1.symm.exp_left ℝ).exp_right ℝ
    simp only [List.map_cons,List.sum_cons,List.prod_cons]
    rw [add_comm (u i),pair_sum_exp huu.1.symm,pair_sum_exp hvv.1,mul_assoc,
      ← mul_assoc T, h.one i _ _ huv.2 hvv.2,mul_assoc T,← mul_assoc _ _ (l.map v).prod,
      hc.eq,mul_assoc,← mul_assoc T,ih ht,mul_assoc]

#print axioms TwistedVacuum.Oriented.one
#print axioms TwistedVacuum.Oriented.list

end TwistedVacuum
end
