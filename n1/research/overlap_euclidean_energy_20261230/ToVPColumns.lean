import ToVPClaim

/-! Scalar linear identities between reflected columns imply the same
identities between their Hilbert vectors, including null corrections. -/
noncomputable section
open Set
open scoped InnerProductSpace
namespace OSInsertion
variable {W H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem determined (A : W → H) (d : Dense (Submodule.span ℂ (range A) : Set H))
    {u v : H} (eq : ∀ a, ⟪A a,u⟫_ℂ = ⟪A a,v⟫_ℂ) : u = v := by
  have h : ∀ w ∈ Submodule.span ℂ (range A), ⟪w,u-v⟫_ℂ = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w h =>
      obtain ⟨a,rfl⟩ := h
      rw [inner_sub_right,eq,sub_self]
    | zero => exact inner_zero_left _
    | add x y _ _ i j => rw [inner_add_left,i,j,add_zero]
    | smul c y _ i => rw [inner_smul_left,i,mul_zero]
  have e : ⟪u-v,u-v⟫_ℂ = 0 :=
    closure_minimal (show (Submodule.span ℂ (range A) : Set H) ⊆ {z | ⟪z,u-v⟫_ℂ = 0} from
      fun z hz => h z hz) (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
      (d (u-v))
  exact sub_eq_zero.mp (inner_self_eq_zero.mp e)

theorem columns_span {A : W → H} {K : W → W → ℂ} {G : Set W}
    (gram : ∀ a b, ⟪A a,A b⟫_ℂ = K a b) (d : Dense (Submodule.span ℂ (range A) : Set H))
    (columns : Columns K G) (M : Submodule ℂ H) (inc : ∀ w ∈ G, A w ∈ M) (b : W) : A b ∈ M := by
  have lift : ∀ f ∈ Submodule.span ℂ ((fun c a => K a c) '' G),
      ∃ v ∈ M, ∀ a, ⟪A a,v⟫_ℂ = f a := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨w,hw,rfl⟩ := h
      exact ⟨A w,inc _ hw,fun a => gram a w⟩
    | zero => exact ⟨0,M.zero_mem,fun _ => inner_zero_right _⟩
    | add x y _ _ i j =>
      obtain ⟨v,h,hv⟩ := i
      obtain ⟨w,k,hw⟩ := j
      exact ⟨v+w,M.add_mem h k,fun a => by rw [inner_add_right,hv,hw];rfl⟩
    | smul c x _ i =>
      obtain ⟨v,h,hv⟩ := i
      exact ⟨c • v,M.smul_mem _ h,fun a => by rw [inner_smul_right,hv];rfl⟩
  obtain ⟨v,h,hv⟩ := lift _ (columns b)
  exact (determined A d (u := v) (v := A b) fun a => (hv a).trans (gram a b).symm) ▸ h

#print axioms OSInsertion.determined
#print axioms OSInsertion.columns_span
end OSInsertion
