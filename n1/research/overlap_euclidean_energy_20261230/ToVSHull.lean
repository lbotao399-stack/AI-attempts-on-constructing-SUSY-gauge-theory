import ToVSExtend

/-! A smooth vector in the orbit closure can be approximated at any input order. -/
noncomputable section
open Set
open scoped SchwartzMap
open GoT GoT.Theory SpacetimeMixing
namespace EuclideanTotal
variable {T : Theory} {s : Set T.L} {d : Set Test}

theorem field_hull (r : LocalCore.Translations T) (b : ZeroEstimate T)
    (hs : Submodule.span ℂ s = ⊤) (hd : ∀ f : Test, HasCompactSupport f → f ∈ closure d)
    (V : T.L) (f : Test) (hf : HasCompactSupport f)
    {v : T.U.smooth} (hv : (v : T.H) ∈ hull T s d) :
    (T.field V f v : T.H) ∈ hull T s d := by
  obtain ⟨N,C,a,e⟩ := b V
  let D := |C * a.sup (schwartzSeminormFamily ℂ E4 ℂ) f| + 1
  have d0 : 0 < D := by unfold D; positivity
  have c : C * a.sup (schwartzSeminormFamily ℂ E4 ℂ) f ≤ D :=
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  have closed : IsClosed (hull T s d : Set T.H) := Submodule.isClosed_topologicalClosure _
  change _ ∈ (hull T s d : Set T.H)
  rw [← closed.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨w,hw,h⟩ := relative T.U (moving T s d) (stable_moving T s d)
    (fun _ : Unit => T.U.energy N) (fun _ => LocalCore.energy_mem _ _) v hv
    (ε / D) (div_pos he d0)
  refine ⟨(T.field V f w : T.H),field_move r b hs hd V f hf hw,?_⟩
  have k := e f (v-w)
  rw [map_sub,Submodule.coe_sub] at k
  rw [dist_eq_norm]
  exact k.trans_lt ((mul_le_mul_of_nonneg_right c (norm_nonneg _)).trans_lt
    ((lt_div_iff₀' d0).mp (h ())))

theorem word_hull (r : LocalCore.Translations T) (b : ZeroEstimate T)
    (hs : Submodule.span ℂ s = ⊤) (hd : ∀ f : Test, HasCompactSupport f → f ∈ closure d)
    (p : List (T.L × Test)) (c : CompactWord (T := T) p) :
    (word T p T.Ω : T.H) ∈ hull T s d := by
  induction p with
  | nil =>
    have e := gen (s := s) (d := d) (T := T) [] 0
    rw [Move.trans_zero] at e
    exact e
  | cons z p ih =>
    exact field_hull r b hs hd z.1 z.2 (c _ (List.mem_cons_self ..))
      (ih (fun y h => c y (List.mem_cons_of_mem _ h)))

theorem local_hull (r : LocalCore.Translations T) (b : ZeroEstimate T)
    (hs : Submodule.span ℂ s = ⊤) (hd : ∀ f : Test, HasCompactSupport f → f ∈ closure d)
    {v : T.U.smooth} (hv : v ∈ T.localVectors) : (v : T.H) ∈ hull T s d := by
  unfold Theory.localVectors at hv
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨p,c,rfl⟩ := h
    exact word_hull r b hs hd p c
  | zero => simp
  | add x y _ _ i j => exact (hull T s d).add_mem i j
  | smul a x _ i => exact (hull T s d).smul_mem a i

#print axioms EuclideanTotal.field_hull
#print axioms EuclideanTotal.word_hull
#print axioms EuclideanTotal.local_hull
end EuclideanTotal
