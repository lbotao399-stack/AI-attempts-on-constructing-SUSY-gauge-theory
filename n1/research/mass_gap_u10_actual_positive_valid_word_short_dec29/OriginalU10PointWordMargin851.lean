import XuGap.OriginalU10AdmittedPointBump851
namespace XuGap.NativeSchwartz
noncomputable section
variable {α:Type}
/-- Finite positive scalar catalogue has a simultaneous positive
strict lower radius. -/
theorem originalU10FiniteMargin851 (P:List α)(v:α→ℝ)(h:∀ p∈P,0<v p):
    ∃ r:ℝ,0<r∧∀ p∈P,r<v p:=by
  induction P with
  | nil=>exact ⟨1,zero_lt_one,by simp⟩
  | cons a P ih=>
    obtain ⟨s,hs,hP⟩:=ih (fun p hp=>h p (List.mem_cons_of_mem a hp))
    have ha:=h a (List.mem_cons_self)
    refine ⟨min (v a/2) s,lt_min (by linarith) hs,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with he|he
    · subst p;exact (min_le_left _ _).trans_lt (by linarith)
    · exact (min_le_right _ _).trans_lt (hP p he)
/-- The exact ordered point word admits one common shrinking radius,
chosen before all its admitted smoothed profiles. -/
theorem originalU10OrderedPointWordMargin851 (P:List α)(t:α→ℝ)
    (h0:∀ p∈P,0<t p)(hg:P.Pairwise (fun p q=>t p<t q)) (ε:ℝ)(he:0<ε):
    ∃ r:ℝ,0<r∧r<ε∧(∀ p∈P,r<t p)∧P.Pairwise (fun p q=>t p+2*r<t q):=by
  induction P with
  | nil=>exact ⟨ε/2,by linarith,by linarith,by simp,by simp⟩
  | cons a P ih=>
    have hh:=List.pairwise_cons.mp hg
    obtain ⟨s,hs,hse,hP,hG⟩:=ih (fun p hp=>h0 p (List.mem_cons_of_mem a hp)) hh.2
    obtain ⟨d,hd,hD⟩:=originalU10FiniteMargin851 P (fun p=>t p-t a)
      (fun p hp=>sub_pos.mpr (hh.1 p hp))
    have ha:=h0 a List.mem_cons_self
    let r:=min (t a/2) (min s (d/4))
    have hr:0<r:=lt_min (by linarith) (lt_min hs (by linarith))
    have hrs:r≤s:=(min_le_right _ _).trans (min_le_left _ _)
    have hrd:r≤d/4:=(min_le_right _ _).trans (min_le_right _ _)
    have hra:r≤t a/2:=min_le_left _ _
    refine ⟨r,hr,hrs.trans_lt hse,?_,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with hpa|hp
      · subst p;linarith
      · exact hrs.trans_lt (hP p hp)
    · rw [List.pairwise_cons]
      refine ⟨?_,hG.imp ?_⟩
      · intro p hp;linarith [hD p hp]
      · intro p q hp;linarith
#print axioms originalU10FiniteMargin851
#print axioms originalU10OrderedPointWordMargin851
end
end XuGap.NativeSchwartz
