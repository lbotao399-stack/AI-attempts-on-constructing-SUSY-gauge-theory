import XuGap.ActualStationaryCountableMarkedEval948

/-! Literal finite expansion of each retained marked coordinate
into actual axial curvature slots. Alternatives are kept as a List,
including repeated identical slots; no division by cardinalities. -/
noncomputable section
namespace XuGap.ActualStationaryCurvatureExpand948
open XuGap.ActualStationaryCountableMarkedEval948
variable {M N:Type*}

def replacement (R:M→List (ℂ×N)) (v:N→ℂ) (m:M):ℂ :=
  ((R m).map (fun t=>t.1*v t.2)).sum

def expand (R:M→List (ℂ×N)) : List M→List (ℂ×List N)
  | []=>[(1,[])]
  | m::p=>(R m).flatMap (fun t=>(expand R p).map (fun q=>(t.1*q.1,t.2::q.2)))

theorem expand_degree (R:M→List (ℂ×N)) (p:List M) (t:ℂ×List N)
    (ht:t∈expand R p):t.2.length=p.length := by
  induction p generalizing t with
  | nil=>simpa [expand] using congrArg (fun t:ℂ×List N=>t.2.length) (List.mem_singleton.mp ht)
  | cons m p ih=>
    obtain ⟨a,ha,hm⟩:=List.mem_flatMap.mp ht
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hm
    simp [ih b hb]

theorem expand_count (R:M→List (ℂ×N)) (p:List M) (B:ℕ)
    (h:∀ m∈p,(R m).length≤B): (expand R p).length≤B^p.length := by
  induction p with
  | nil=>simp [expand]
  | cons m p ih=>
    have hm:=h m (by simp)
    have hh:=ih (fun n hn=>h n (by simp [hn]))
    have he (q:List (ℂ×N)) :
      (q.flatMap (fun t=>(expand R p).map (fun v=>(t.1*v.1,t.2::v.2)))).length =
        q.length*(expand R p).length := by
      induction q with
      | nil=>simp
      | cons a q ih=>simp [List.flatMap_cons,ih,Nat.add_mul,add_comm]
    rw [expand,he]
    exact (Nat.mul_le_mul hm hh).trans_eq (by simp [pow_succ,mul_comm])

theorem list_sum_mul (c:ℂ) (p:List ℂ):((p.map (fun z=>c*z)).sum)=c*p.sum := by
  induction p with
  | nil=>simp
  | cons h p ih=>simp [ih,mul_add]

theorem list_flat_read {A B:Type*} (p:List A) (f:A→List B) (g:B→ℂ) :
    ((p.flatMap f).map g).sum=(p.map (fun a=>((f a).map g).sum)).sum := by
  induction p with
  | nil=>rfl
  | cons a p ih=>simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

theorem expand_read (R:M→List (ℂ×N)) (v:N→ℂ) (p:List M) :
    ((expand R p).map (fun t=>eval v t.1 t.2)).sum=eval (replacement R v) 1 p := by
  induction p with
  | nil=>simp [expand,eval]
  | cons m p ih=>
    rw [expand,list_flat_read]
    have he (a:ℂ×N) :
        (((expand R p).map (fun q=>(a.1*q.1,a.2::q.2))).map (fun t=>eval v t.1 t.2)).sum =
        (a.1*v a.2)*((expand R p).map (fun q=>eval v q.1 q.2)).sum := by
      rw [←list_sum_mul,List.map_map,List.map_map]
      apply congrArg List.sum
      congr 1
      funext q
      simp [eval,Function.comp_def]
      ring
    simp_rw [he,ih,eval,one_mul,List.map_cons,List.prod_cons]
    let z:ℂ := (p.map (replacement R v)).prod
    change ((R m).map (fun a=>a.1*v a.2*z)).sum = replacement R v m*z
    unfold replacement
    rw [mul_comm _ z,←list_sum_mul,List.map_map]
    apply congrArg List.sum
    congr 1
    funext a
    simp only [Function.comp_apply]
    ring

end XuGap.ActualStationaryCurvatureExpand948
end
#print axioms XuGap.ActualStationaryCurvatureExpand948.expand_degree
#print axioms XuGap.ActualStationaryCurvatureExpand948.expand_read

#print axioms XuGap.ActualStationaryCurvatureExpand948.expand_count
