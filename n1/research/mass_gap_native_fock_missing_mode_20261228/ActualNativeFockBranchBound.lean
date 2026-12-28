import XuGap.ActualNativeFockSelection
namespace XuGap.ActualNativeFockSelection
noncomputable section
open scoped BigOperators
open XuGap.MagneticFock947 XuGap.ActualNativeFockWord XuGap.ActualNativeFockCount
theorem branch_product_le {n:ℕ} (w:List (BranchSlot n)) (e C:ℝ)
    (he:0≤e) (hC:0≤C)
    (hbound:∀ s∈w,vecNorm s.vector≤(if s.usesMissing then e else C)):
    (w.map fun s=>vecNorm s.vector).prod ≤ e^(branchCount w)*C^(w.length-branchCount w):=by
  induction w with
  | nil=>simp [branchCount]
  | cons s w ih=>
      have hb:=hbound s (List.mem_cons_self)
      have hn:=ih (fun a ha=>hbound a (List.mem_cons_of_mem _ ha))
      have hnonneg:0≤(w.map fun s=>vecNorm s.vector).prod:=by
        apply List.prod_nonneg
        intro a ha
        obtain ⟨t,ht,rfl⟩:=List.mem_map.mp ha
        exact vecNorm_nonneg _
      have hcount:branchCount w≤w.length:=List.length_filter_le _ _
      rw [List.map_cons,List.prod_cons]
      cases hs:s.usesMissing
      · simp [hs] at hb
        have hEq:branchCount (s::w)=branchCount w:=by simp [branchCount,hs]
        rw [hEq,List.length_cons]
        have hl:w.length+1-branchCount w=(w.length-branchCount w)+1:=by omega
        rw [hl,pow_succ]
        exact (mul_le_mul hb hn hnonneg hC).trans_eq (by ring_nf)
      · simp [hs] at hb
        have hEq:branchCount (s::w)=branchCount w+1:=by simp [branchCount,hs]
        rw [hEq,List.length_cons,pow_succ]
        have hl:w.length+1-(branchCount w+1)=w.length-branchCount w:=by omega
        rw [hl]
        exact (mul_le_mul hb hn hnonneg he).trans_eq (by ring_nf)

theorem branch_fully_occupied_bound {n:ℕ} (E:Finset (Fin n)) (w:List (BranchSlot n))
    (f:Fock n) (hf:countBounded E 0 f)
    (houtside:∀ s∈w,s.creator=true→s.small=false→∀ i∈E,s.vector i=0)
    (o:Occupation n) (ho:∀ i∈E,o i=true)
    (e C:ℝ) (he:0≤e) (hC:e≤C)
    (hbound:∀ s∈w,vecNorm s.vector≤(if s.usesMissing then e else C)):
    ‖vectorWord (w.map BranchSlot.action) f o‖≤
      e^E.card*C^(w.length-E.card)*fockNorm f:=by
  have hC0:0≤C:=he.trans hC
  by_cases hk:branchCount w<E.card
  · rw [branch_zero_if_too_few E w f hf houtside o ho hk,norm_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg he _) (pow_nonneg hC0 _)) (fockNorm_nonneg _)
  · have hkc:E.card≤branchCount w:=Nat.le_of_not_gt hk
    have hkw:branchCount w≤w.length:=List.length_filter_le _ _
    have hh:branchCount w=E.card+(branchCount w-E.card):=by omega
    have hj:w.length-E.card=(branchCount w-E.card)+(w.length-branchCount w):=by omega
    have hpp:e^(branchCount w)*C^(w.length-branchCount w)≤e^E.card*C^(w.length-E.card):=by
      calc
        _=e^E.card*e^(branchCount w-E.card)*C^(w.length-branchCount w):=by
          rw [←pow_add,←hh]
        _≤e^E.card*C^(branchCount w-E.card)*C^(w.length-branchCount w):=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hC _) (pow_nonneg he _)) (pow_nonneg hC0 _)
        _=_:=by rw [mul_assoc,←pow_add,←hj]
    have hb:=branch_product_le w e C he hC0 hbound
    have hw:=vectorWord_norm_le (w.map BranchSlot.action) f
    simp only [List.map_map,Function.comp_apply,BranchSlot.action] at hw
    exact (fockNorm_point_le _ _).trans (hw.trans
      (mul_le_mul_of_nonneg_right (hb.trans hpp) (fockNorm_nonneg _)))

end
end XuGap.ActualNativeFockSelection
#print axioms XuGap.ActualNativeFockSelection.branch_product_le
#print axioms XuGap.ActualNativeFockSelection.branch_fully_occupied_bound
