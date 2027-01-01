import TargetGenerationWords.Approximation

/-! Finite combinations may be expanded after their coefficients have been fixed. The proof has no uniform coefficient assumption. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Word V → ℂ} {M : Submodule ℂ V} {U : Set Space}
    {F G : Context V → ℂ}
theorem approximate (a : ∀ L : List (Context V), (∀ q ∈ L, Beside U (q.1 ++ q.2)) →
    ∀ ε : ℝ, 0 < ε → ∃ G : Context V → ℂ, admits W M U G ∧ ∀ q ∈ L, ‖F q - G q‖ ≤ ε) :
    admits W M U F := by
  intro L h ε ep
  obtain ⟨A,H,b⟩ := a L h _ (half_pos ep)
  obtain ⟨E,i,e⟩ := H L h _ (half_pos ep)
  refine ⟨E,i,fun q hq => ?_⟩
  rw [← sub_add_sub_cancel (F q) (A q) (poly W q E)]
  exact (norm_add_le _ _).trans ((add_le_add (b _ hq) (e _ hq)).trans_eq (add_halves ε))

theorem agrees (a : admits W M U G)
    (b : ∀ q, Beside U (q.1 ++ q.2) → F q = G q) : admits W M U F := by
  intro L h ε ep
  obtain ⟨E,i,e⟩ := a L h ε ep
  exact ⟨E,i,fun q hq => (b q (h q hq)).symm ▸ e q hq⟩

theorem expand (E : SumOf V) (y : Context V → Context V)
    (a : ∀ z ∈ E, admits W M U (fun q => read W (y q) z.2)) :
    admits W M U (fun q => poly W (y q) E) :=
  sum E (fun z q => z.1 * read W (y q) z.2) (fun z hz => scale (a z hz) _)

theorem generated_iff (v : V) :
    generated W M v ↔ ∀ (f : Test) (D : Set Space), HasCompactSupport f →
      IsOpen D → tsupport f ⊆ D → admits W M D (fun q => read W q [(v,f)]) := Iff.rfl

theorem low {v : V} (h : v ∈ M) : generated W M v :=
  (generated_iff v).mpr fun _ _ hc _ a => term (single hc a h)

theorem combine (s : Words.SmearedLaws W) (z : ℂ) {v v' : V}
    (a : generated W M v) (b : generated W M v') : generated W M (z • v + v') := by
  refine (generated_iff _).mpr fun f D hc op sub =>
    agrees (add (scale ((generated_iff _).mp a f D hc op sub) z)
      ((generated_iff _).mp b f D hc op sub)) ?_
  intro q hq
  have m := single (M := ⊤) (v := v) hc sub Submodule.mem_top
  simpa only [read,List.append_assoc,List.cons_append,List.nil_append] using
    s.linear_label q.1 q.2 z v v' f
      (by simpa using Lower.Passage.insertWord hq m)

end
end TargetGenerationWords

#print axioms TargetGenerationWords.approximate
#print axioms TargetGenerationWords.agrees
#print axioms TargetGenerationWords.expand
#print axioms TargetGenerationWords.generated_iff
#print axioms TargetGenerationWords.low
#print axioms TargetGenerationWords.combine
