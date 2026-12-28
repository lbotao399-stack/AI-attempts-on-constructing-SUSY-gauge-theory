import XuGap.ActualNativeFockSplit
namespace XuGap.ActualNativeFockSelection
noncomputable section
open scoped BigOperators
open XuGap.MagneticFock947 XuGap.ActualNativeFockWord XuGap.ActualNativeFockCount

theorem splitBranches_roster {n:ℕ} (w:List (SplitSlot n))
    (E:Finset (Fin n)) (e C:ℝ)
    (hout:∀ s∈w,s.creator=true→∀ i∈E,s.outside i=0)
    (hb:∀ s∈w,vecNorm s.whole≤C ∧ vecNorm s.outside≤C ∧ vecNorm s.small≤e):
    ∀ b∈splitBranches w,b.length=w.length ∧
      (∀ s∈b,s.creator=true→s.small=false→∀ i∈E,s.vector i=0) ∧
      (∀ s∈b,vecNorm s.vector≤(if s.usesMissing then e else C)):=by
  induction w with
  | nil=>
      intro b h
      simp [splitBranches] at h
      subst b
      simp
  | cons s w ih=>
      have hr:=ih (fun t ht=>hout t (List.mem_cons_of_mem _ ht))
        (fun t ht=>hb t (List.mem_cons_of_mem _ ht))
      intro b h
      cases hc:s.creator
      · simp [splitBranches,hc,List.mem_map] at h
        obtain ⟨b,hb',rfl⟩:=h
        obtain ⟨hl,hout',hn⟩:=hr b hb'
        refine ⟨by simp [hl],?_,?_⟩
        · intro t ht ht1 ht2
          rcases List.mem_cons.mp ht with h|h
          · subst t; simp at ht1
          · exact hout' t h ht1 ht2
        · intro t ht
          rcases List.mem_cons.mp ht with h|h
          · subst t
            simpa [BranchSlot.usesMissing] using (hb s (List.mem_cons_self)).1
          · exact hn t h
      · simp [splitBranches,hc,List.mem_append,List.mem_map] at h
        rcases h with ⟨b,hb',rfl⟩|⟨b,hb',rfl⟩
        · obtain ⟨hl,hout',hn⟩:=hr b hb'
          refine ⟨by simp [hl],?_,?_⟩
          · intro t ht ht1 ht2
            rcases List.mem_cons.mp ht with h|h
            · subst t; exact hout s (List.mem_cons_self) hc
            · exact hout' t h ht1 ht2
          · intro t ht
            rcases List.mem_cons.mp ht with h|h
            · subst t
              simpa [BranchSlot.usesMissing] using (hb s (List.mem_cons_self)).2.1
            · exact hn t h
        · obtain ⟨hl,hout',hn⟩:=hr b hb'
          refine ⟨by simp [hl],?_,?_⟩
          · intro t ht ht1 ht2
            rcases List.mem_cons.mp ht with h|h
            · subst t; simp at ht2
            · exact hout' t h ht1 ht2
          · intro t ht
            rcases List.mem_cons.mp ht with h|h
            · subst t
              simpa [BranchSlot.usesMissing] using (hb s (List.mem_cons_self)).2.2
            · exact hn t h

theorem list_sum_point_norm_le {n:ℕ} {ι:Type*} (l:List ι) (f:ι→Fock n)
    (o:Occupation n) (C:ℝ) (h:∀ i∈l,‖f i o‖≤C):
    ‖((l.map f).sum) o‖≤(l.length:ℝ)*C:=by
  induction l with
  | nil=>simp
  | cons a l ih=>
      simp only [List.map_cons,List.sum_cons,Pi.add_apply,List.length_cons,Nat.cast_succ,add_mul,one_mul]
      calc
        _≤‖f a o‖+‖((l.map f).sum) o‖:=norm_add_le _ _
        _≤C+(l.length:ℝ)*C:=add_le_add (h a (List.mem_cons_self))
          (ih (fun b hb=>h b (List.mem_cons_of_mem _ hb)))
        _=_:=add_comm _ _

theorem original_word_missing_mode_bound {n:ℕ} (w:List (SplitSlot n))
    (E:Finset (Fin n)) (e C:ℝ) (he:0≤e) (hC:e≤C)
    (hsplit:∀ s∈w,s.creator=true→s.whole=s.outside+s.small)
    (hout:∀ s∈w,s.creator=true→∀ i∈E,s.outside i=0)
    (hb:∀ s∈w,vecNorm s.whole≤C ∧ vecNorm s.outside≤C ∧ vecNorm s.small≤e)
    (f:Fock n) (hf:countBounded E 0 f) (o:Occupation n) (ho:∀ i∈E,o i=true):
    ‖vectorWord (w.map originalAction) f o‖≤
      (2:ℝ)^w.length*(e^E.card*C^(w.length-E.card)*fockNorm f):=by
  let d:=e^E.card*C^(w.length-E.card)*fockNorm f
  have hd:0≤d:=by
    dsimp [d]
    exact mul_nonneg (mul_nonneg (pow_nonneg he _) (pow_nonneg (he.trans hC) _)) (fockNorm_nonneg _)
  rw [splitBranches_exact w hsplit f]
  have hro:=splitBranches_roster w E e C hout hb
  have hpt:∀ b∈splitBranches w,‖vectorWord (b.map BranchSlot.action) f o‖≤d:=by
    intro b h
    obtain ⟨hl,hout',hb'⟩:=hro b h
    unfold d
    rw [←hl]
    exact branch_fully_occupied_bound E b f hf hout' o ho e C he hC hb'
  refine (list_sum_point_norm_le (splitBranches w)
    (fun b=>vectorWord (b.map BranchSlot.action) f) o d hpt).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast splitBranches_length_le w) hd

end
end XuGap.ActualNativeFockSelection
#print axioms XuGap.ActualNativeFockSelection.splitBranches_roster
#print axioms XuGap.ActualNativeFockSelection.list_sum_point_norm_le
#print axioms XuGap.ActualNativeFockSelection.original_word_missing_mode_bound
