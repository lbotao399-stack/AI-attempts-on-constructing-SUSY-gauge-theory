import ActualOldNativeRatioComplexAllVertexMass432
/-! Enlarge each TRUE original physical read vertex to its actual
formula-locality neighborhood, counted once per label for support
membership but use full ordered occurrence count as positive price.
No independence or numerical-nonzero support extrapolation. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {G I X:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I][Fintype X][DecidableEq X]
variable [DecidableEq (RatioLabel G I)]
def actualOldNativeRatioSupportUnion432(loc:I↪G)(P:G→Finset X)(l:RatioLabel G I):Finset X:=
    (ratioFullReads loc l).toFinset.biUnion P

theorem actualOldNativeRatioSupportRootSum432(loc:I↪G)(P:G→Finset X)(F:Finset (RatioLabel G I))(b:RatioLabel G I→ℝ)
    (hb:∀l∈F,0≤b l)(x:X):
    (∑l∈F.filter (fun l=>x∈actualOldNativeRatioSupportUnion432 loc P l),b l)≤
      ∑p∈Finset.univ.filter (fun p:G=>x∈P p),∑l∈F,b l*((ratioFullReads loc l).count p:ℝ):=by
  rw [Finset.sum_filter]
  calc
    _≤∑l∈F,∑p∈Finset.univ.filter (fun p:G=>x∈P p),b l*((ratioFullReads loc l).count p:ℝ):=by
      apply Finset.sum_le_sum
      intro l hl
      by_cases hx:x∈actualOldNativeRatioSupportUnion432 loc P l
      · obtain ⟨p,hp,hxp⟩:=Finset.mem_biUnion.mp hx
        have hp':p∈ratioFullReads loc l:=List.mem_toFinset.mp hp
        have hc:1≤((ratioFullReads loc l).count p:ℝ):=by exact_mod_cast Nat.succ_le_of_lt (List.count_pos_iff.mpr hp')
        simp only [hx,if_true]
        calc
          _=b l*1:=by ring
          _≤b l*((ratioFullReads loc l).count p:ℝ):=mul_le_mul_of_nonneg_left hc (hb l hl)
          _≤_:=Finset.single_le_sum (f:=fun p=>b l*((ratioFullReads loc l).count p:ℝ))
            (fun _ _=>mul_nonneg (hb l hl) (Nat.cast_nonneg _)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxp⟩)
      · simp only [hx,if_false]
        exact Finset.sum_nonneg fun _ _=>mul_nonneg (hb l hl) (Nat.cast_nonneg _)
    _=_:=Finset.sum_comm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioSupportRootSum432
