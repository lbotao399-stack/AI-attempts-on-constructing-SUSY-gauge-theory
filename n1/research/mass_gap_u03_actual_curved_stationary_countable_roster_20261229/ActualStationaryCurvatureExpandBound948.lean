import XuGap.ActualStationaryCurvatureExpand948

/-! Bound the literal expanded curvature alternatives. Original
signed plaquette coefficients have modulus ≤1; retain every term
and count polynomial placement multiplicity separately. -/
noncomputable section
namespace XuGap.ActualStationaryCurvatureExpandBound948
open XuGap.ActualStationaryCurvatureExpand948
open XuGap.ActualStationaryCountableMarkedEval948
variable {M N:Type*}

theorem expand_coefficient (R:M→List (ℂ×N)) (p:List M)
    (h:∀ m∈p,∀ t∈R m,‖t.1‖≤1) (t:ℂ×List N) (ht:t∈expand R p): ‖t.1‖≤1 := by
  induction p generalizing t with
  | nil=>
    have he : t=(1,[]) := List.mem_singleton.mp ht
    simp [he]
  | cons m p ih=>
    obtain ⟨a,ha,hm⟩:=List.mem_flatMap.mp ht
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hm
    change ‖a.1*b.1‖≤1
    rw [norm_mul]
    exact (mul_le_mul (h m (by simp) a ha) (ih (fun m hm=>h m (by simp [hm])) b hb)
      (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)

theorem norm_eval_bound (v:N→ℂ) (M:ℝ) (hM:0≤M)
    (p:List N) (h:∀ n∈p,‖v n‖≤M) (z:ℂ) :
    ‖eval v z p‖≤‖z‖*M^p.length := by
  unfold eval
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  induction p with
  | nil=>simp
  | cons a p ih=>
    simp only [List.map_cons,List.prod_cons,List.length_cons,norm_mul,pow_succ]
    rw [mul_comm (M^p.length) M]
    exact mul_le_mul (h a (by simp)) (ih (fun n hn=>h n (by simp [hn]))) (norm_nonneg _) hM

theorem expanded_term_norm (R:M→List (ℂ×N)) (p:List M)
    (z:ℂ) (v:N→ℂ) (B:ℝ) (hB:0≤B)
    (hc:∀ m∈p,∀ t∈R m,‖t.1‖≤1) (hv:∀ n,‖v n‖≤B)
    (t:ℂ×List N) (ht:t∈expand R p):
    ‖eval v (z*t.1) t.2‖≤‖z‖*B^p.length := by
  have h := norm_eval_bound v B hB t.2 (fun n _=>hv n) (z*t.1)
  rw [expand_degree R p t ht,norm_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (expand_coefficient R p hc t ht) (norm_nonneg z)).trans_eq (mul_one _))
    (pow_nonneg hB _))

end XuGap.ActualStationaryCurvatureExpandBound948
end
#print axioms XuGap.ActualStationaryCurvatureExpandBound948.expand_coefficient
#print axioms XuGap.ActualStationaryCurvatureExpandBound948.expanded_term_norm
