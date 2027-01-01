import TargetGenerationWords.Spanning

/-! One finite testing list works for every linear functional chosen later, including errors whose coefficients depend on the testing list. -/

namespace TargetGenerationWords
noncomputable section
variable {I E : Type} [AddCommGroup E] [Module ℂ E]
    {r : I → E} {P : I → Prop} {ε : ℝ}
def enough (P : I → Prop) (r : I → E) (L : List I) (ε : ℝ) : Prop :=
  ∃ (K : List I) (δ : ℝ), 0 < δ ∧ (∀ k ∈ K, P k) ∧
    ∀ f : E →ₗ[ℂ] ℂ, (∀ k ∈ K, ‖f (r k)‖ ≤ δ) → ∀ i ∈ L, ‖f (r i)‖ ≤ ε

theorem one_vector {x : E} (b : x ∈ Submodule.span ℂ (r '' {i | P i})) :
    ∀ ε : ℝ, 0 < ε → ∃ (K : List I) (δ : ℝ), 0 < δ ∧ (∀ k ∈ K, P k) ∧
      ∀ f : E →ₗ[ℂ] ℂ, (∀ k ∈ K, ‖f (r k)‖ ≤ δ) → ‖f x‖ ≤ ε := by
  induction b using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,hi,rfl⟩ := h
    exact fun ε he => ⟨[i],ε,he,by simpa using hi,fun _ e => e _ List.mem_cons_self⟩
  | zero => exact fun ε he => ⟨[],ε,he,by simp,fun f _ => by simpa using he.le⟩
  | add x y _ _ a b =>
    intro ε he
    obtain ⟨K,c,hc,k,u⟩ := a _ (half_pos he)
    obtain ⟨L,d,hd,l,v⟩ := b _ (half_pos he)
    refine ⟨K ++ L,min c d,lt_min hc hd,List.forall_mem_append.mpr ⟨k,l⟩,fun f e => ?_⟩
    rw [map_add]
    have i := u f fun z hz => (e z (List.mem_append_left _ hz)).trans (min_le_left _ _)
    have j := v f fun z hz => (e z (List.mem_append_right _ hz)).trans (min_le_right _ _)
    exact (norm_add_le _ _).trans ((add_le_add i j).trans_eq (add_halves ε))
  | smul z x _ h =>
    intro ε he
    have p : 0 < ‖z‖+1 := by positivity
    obtain ⟨K,c,hc,k,u⟩ := h _ (div_pos he p)
    refine ⟨K,c,hc,k,fun f e => ?_⟩
    rw [map_smul,smul_eq_mul,norm_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _)).trans ((le_div_iff₀' p).mp (u f e))

theorem testing_list {L : List I} (he : 0 < ε)
    (a : ∀ i ∈ L, r i ∈ Submodule.span ℂ (r '' {i | P i})) :
    enough P r L ε := by
  induction L with
  | nil => exact ⟨[],ε,he,by simp,fun _ _ => by simp⟩
  | cons i L ih =>
    obtain ⟨K,c,hc,k,u⟩ := one_vector (a i List.mem_cons_self) ε he
    obtain ⟨J,d,hd,j,v⟩ := ih fun z hz => a z (List.mem_cons_of_mem _ hz)
    refine ⟨K ++ J,min c d,lt_min hc hd,List.forall_mem_append.mpr ⟨k,j⟩,fun f e =>
      List.forall_mem_cons.mpr ⟨u f ?_,v f ?_⟩⟩
    · exact fun z hz => (e z (List.mem_append_left _ hz)).trans (min_le_left _ _)
    · exact fun z hz => (e z (List.mem_append_right _ hz)).trans (min_le_right _ _)

end
end TargetGenerationWords

#print axioms TargetGenerationWords.enough
#print axioms TargetGenerationWords.one_vector
#print axioms TargetGenerationWords.testing_list
