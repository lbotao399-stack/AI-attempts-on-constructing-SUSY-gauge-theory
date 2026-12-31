import OriginalActualHeldMixedBell432
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic
noncomputable section
namespace XuGap.OriginalActualHeldMixedBellBudget432
open OriginalActualHeldMixedBell432
variable {M:Type*}

theorem move_to_front (a:M) (B K:List M):
    (B++a::K).Perm (a::(B++K)):=by
  induction B with
  | nil=>rfl
  | cons b B ih=>
    exact (List.Perm.cons b ih).trans (List.Perm.swap a b (B++K))

theorem strike_preserves (a:M) (L P:List (List M)) (h:P∈strikeMark a L)
    (hn:∀ b∈L,b≠[]):
    P.flatten.Perm (a::L.flatten) ∧ ∀ b∈P,b≠[]:=by
  induction L generalizing P with
  | nil=>simp [strikeMark] at h
  | cons b L ih=>
    simp only [strikeMark,List.mem_cons,List.mem_map] at h
    rcases h with rfl|⟨K,hK,rfl⟩
    · refine ⟨by simp,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · simp
      · exact hn c (List.mem_cons_of_mem _ hc)
    · obtain ⟨hp,hpos⟩:=ih K hK (fun c hc=>hn c (List.mem_cons_of_mem _ hc))
      refine ⟨?_,?_⟩
      · change (b++K.flatten).Perm (a::(b++L.flatten))
        exact (hp.append_left b).trans (move_to_front a b L.flatten)
      · intro c hc
        rcases List.mem_cons.mp hc with rfl|hc
        · exact hn _ List.mem_cons_self
        · exact hpos c hc

theorem partition_preserves (l:List M) (P:List (List M)) (h:P∈partitions l):
    P.flatten.Perm l ∧ ∀ b∈P,b≠[]:=by
  induction l generalizing P with
  | nil=>
    have hh:P=[]:=by simpa [partitions] using h
    subst P
    simp
  | cons a l ih=>
    obtain ⟨K,hK,hP⟩:=List.mem_flatMap.mp h
    obtain ⟨hp,hn⟩:=ih K hK
    rcases List.mem_cons.mp hP with rfl|hstrike
    · refine ⟨?_,?_⟩
      · exact List.Perm.cons a hp
      · intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · simp
        · exact hn b hb
    · obtain ⟨hs,hpos⟩:=strike_preserves a K P hstrike hn
      exact ⟨hs.trans (List.Perm.cons a hp),hpos⟩

theorem blocks_le_marks (P:List (List M)) (h:∀ b∈P,b≠[]): P.length≤P.flatten.length:=by
  induction P with
  | nil=>simp
  | cons b P ih=>
    have hb:=h b List.mem_cons_self
    have hbl:0<b.length:=List.length_pos_iff.mpr hb
    have ht:=ih (fun c hc=>h c (List.mem_cons_of_mem _ hc))
    simp only [List.length_cons,List.flatten_cons,List.length_append]
    omega

theorem blockTerm_norm (f:List M→ℂ) (P:List (List M)) (A:ℝ) (hA:0≤A)
    (h:∀ b∈P,‖f b‖≤A):‖blockTerm f P‖≤A^P.length:=by
  induction P with
  | nil=>simp [blockTerm]
  | cons b P ih=>
    have hb:=h b List.mem_cons_self
    have hP:=ih (fun c hc=>h c (List.mem_cons_of_mem _ hc))
    simp only [blockTerm,List.map_cons,List.prod_cons,norm_mul,List.length_cons,pow_succ]
    exact (mul_le_mul hb hP (norm_nonneg _) hA).trans_eq (mul_comm _ _)

theorem blockSum_norm (f:List M→ℂ) (P:List (List (List M))) (A:ℝ)
    (h:∀ L∈P,‖blockTerm f L‖≤A):‖blockSum f P‖≤(P.length:ℝ)*A:=by
  induction P with
  | nil=>simp [blockSum]
  | cons L P ih=>
    have h1:=h L List.mem_cons_self
    have h2:=ih (fun K hK=>h K (List.mem_cons_of_mem _ hK))
    change ‖blockTerm f L+blockSum f P‖≤((P.length+1:ℕ):ℝ)*A
    exact (norm_add_le _ _).trans (by push_cast; linarith)

theorem actual_mixed_score_norm (l:List M) (f:List M→ℂ) (A:ℝ) (hA:1≤A)
    (h:∀ L∈partitions l,∀ b∈L,‖f b‖≤A):
    ‖blockSum f (partitions l)‖≤((partitions l).length:ℝ)*A^l.length:=by
  apply blockSum_norm
  intro L hL
  obtain ⟨hp,hn⟩:=partition_preserves l L hL
  apply (blockTerm_norm f L A (by linarith) (h L hL)).trans
  exact pow_le_pow_right₀ hA ((blocks_le_marks L hn).trans_eq hp.length_eq)

end XuGap.OriginalActualHeldMixedBellBudget432
#print axioms XuGap.OriginalActualHeldMixedBellBudget432.move_to_front
#print axioms XuGap.OriginalActualHeldMixedBellBudget432.strike_preserves
#print axioms XuGap.OriginalActualHeldMixedBellBudget432.partition_preserves
#print axioms XuGap.OriginalActualHeldMixedBellBudget432.blocks_le_marks
#print axioms XuGap.OriginalActualHeldMixedBellBudget432.blockTerm_norm
#print axioms XuGap.OriginalActualHeldMixedBellBudget432.blockSum_norm
#print axioms XuGap.OriginalActualHeldMixedBellBudget432.actual_mixed_score_norm
