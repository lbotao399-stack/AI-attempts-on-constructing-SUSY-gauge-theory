import TargetReconstruction.WardInputs.OperatorWords

namespace TargetReconstruction.Ward
open Matrix Paper
open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-- The Ward identity gives adjointness by moving successive letters to the right word. -/
theorem adjointNode : AdjointNode := by
  intro V _ _ o T W D h u w Ω hΩ
  induction u generalizing w with
  | nil =>
    change ⟪((0 : T.domain) : T.H), (T.word w Ω : T.H)⟫_ℂ =
      ⟪(Ω : T.H), (T.vary o D w Ω : T.H)⟫_ℂ
    rw [Submodule.coe_zero, inner_zero_left, hΩ, h w Ω hΩ]
  | cons e u ih =>
    obtain ⟨v,f⟩ := e
    obtain ⟨g,hg⟩ := Deriv.exists_conj_test f
    exact Operator.adjoint_cons W D v f (T.word u Ω) (T.vary o (o.adjointVariation D) u Ω)
      (T.word w Ω) (T.vary o D w Ω) g hg (ih ((o.star (o.par v),g) :: w))

namespace Operator

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}

/-- A charge acts by the specified variation on vacuum words. -/
def Acts (W : Wightman o T) (D : Module.End ℂ V) (q : Module.End ℂ T.domain) : Prop :=
  ∀ w, q (T.word w ⟨T.vacuum,W.vacuum_mem⟩) = T.vary o D w ⟨T.vacuum,W.vacuum_mem⟩

variable {W : Wightman o T} {D E : Module.End ℂ V} {q r : Module.End ℂ T.domain}

/-- Two formally adjoint variations yield a pair of linear charges. -/
theorem pair (W : Wightman o T) (D E : Module.End ℂ V)
    (h : ∀ u w (Ω : T.domain), (Ω : T.H) = T.vacuum →
      ⟪T.vary o E u Ω, T.word w Ω⟫_ℂ = ⟪T.word u Ω, T.vary o D w Ω⟫_ℂ) :
    ∃ q r, Acts W D q ∧ Acts W E r := by
  let Ω : T.domain := ⟨T.vacuum,W.vacuum_mem⟩
  obtain ⟨q,hq⟩ := extend W D E Ω rfl (fun u w => h u w Ω rfl)
  obtain ⟨r,hr⟩ := extend W E D Ω rfl (fun u w => by
    simpa only [inner_conj_symm] using congrArg (conj : ℂ → ℂ) (h w u Ω rfl).symm)
  exact ⟨q,r,hq,hr⟩

/-- Adjointness on single words extends to their span by sesquilinearity. -/
theorem adjoint_span (hq : Acts W D q) (hr : Acts W E r)
    (h : ∀ u w (Ω : T.domain), (Ω : T.H) = T.vacuum →
      ⟪T.vary o E u Ω, T.word w Ω⟫_ℂ = ⟪T.word u Ω, T.vary o D w Ω⟫_ℂ)
    (ψ : T.domain) (hψ : ψ ∈ T.words Set.univ) (χ : T.domain) (hχ : χ ∈ T.words Set.univ) :
    ⟪r ψ, χ⟫_ℂ = ⟪ψ, q χ⟫_ℂ := by
  induction hψ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨u,Ω,hΩ,_,rfl⟩ := hψ
    obtain rfl : Ω = ⟨T.vacuum,W.vacuum_mem⟩ := Subtype.ext hΩ
    induction hχ using Submodule.span_induction with
    | mem χ hχ =>
      obtain ⟨w,Ω,hΩ,_,rfl⟩ := hχ
      obtain rfl : Ω = ⟨T.vacuum,W.vacuum_mem⟩ := Subtype.ext hΩ
      rw [hr u, hq w]
      exact h u w _ rfl
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, inner_add_right, inner_add_right, ha, hb]
    | smul _ _ _ ha => rw [map_smul, inner_smul_right, inner_smul_right, ha]
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, inner_add_left, inner_add_left, ha, hb]
  | smul _ _ _ ha => rw [map_smul, inner_smul_left, inner_smul_left, ha]

/-- The recursive definition of variation gives the graded commutator on the span. -/
theorem commutator (hq : Acts W D q) (v : V) (f : Test)
    (χ : T.domain) (hχ : χ ∈ T.words Set.univ) :
    q (T.field v f χ) = T.field (D v) f χ + T.field (o.par v) f (q χ) := by
  induction hχ using Submodule.span_induction with
  | mem χ hχ =>
    obtain ⟨w,Ω,hΩ,_,rfl⟩ := hχ
    obtain rfl : Ω = ⟨T.vacuum,W.vacuum_mem⟩ := Subtype.ext hΩ
    rw [hq w]
    exact hq ((v,f) :: w)
  | zero => simp
  | add _ _ _ _ ha hb => simp only [map_add, ha, hb]; abel
  | smul _ _ _ ha => simp only [map_smul, ha, smul_add]

/-- Taking matrix elements gives the weak variation with the parity field on the left. -/
theorem variation (hq : Acts W D q) (v : V) (f g : Test) (hg : ∀ x, g x = conj (f x))
    (ψ χ : T.domain) (hχ : χ ∈ T.words Set.univ) :
    ⟪ψ, q (T.field v f χ)⟫_ℂ - ⟪T.field (o.star (o.par v)) g ψ, q χ⟫_ℂ =
      ⟪ψ, T.field (D v) f χ⟫_ℂ := by
  have ha : ⟪T.field (o.star (o.par v)) g ψ, q χ⟫_ℂ = ⟪ψ, T.field (o.par v) f (q χ)⟫_ℂ :=
    Algebra.adj W _ f g hg ψ (q χ)
  rw [commutator hq v f χ hχ, inner_add_right, ha, add_sub_cancel_right]

/-- The central rotation defining parity commutes with every rotation. -/
theorem rot_par (o : Ops V) (A B : SL2) (v : V) :
    o.rot (A,B) (o.par v) = o.par (o.rot (A,B) v) := by
  have h : (A,B) * ((-1,-1) : SL2 × SL2) = (-1,-1) * (A,B) := by ext <;> simp
  unfold Ops.par
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, h]

variable {δ : Fin 2 → Module.End ℂ V} {Q : Fin 2 → Module.End ℂ T.domain}

/-- Moving a word and all its variations gives the spinor transformation law. -/
theorem move_word (W : Wightman o T) (R : Rotates o T δ) (a : Space) {A B : SL2}
    (hB : IsConj A B) (Ω : T.domain) (hΩ : (Ω : T.H) = T.vacuum) (w : Word V) :
    ∃ u, move W a A (T.word w Ω) = T.word u Ω ∧
      ∀ α, move W a A (T.vary o (δ α) w Ω) =
        ∑ β, (A⁻¹).val α β • T.vary o (δ β) u Ω := by
  induction w with
  | nil =>
    refine ⟨[], Subtype.ext ?_, fun α => by simp [Theory.vary]⟩
    change T.poincare a A Ω = Ω
    rw [hΩ, W.vacuum_invariant]
  | cons e w ih =>
    obtain ⟨v,f⟩ := e
    obtain ⟨u,hu,hv⟩ := ih
    obtain ⟨g,hg⟩ := Restrict.exists_moved a A f
    refine ⟨(o.rot (A,B) v,g) :: u, ?_, fun α => ?_⟩
    · exact (move_field W a hB v hg (T.word w Ω)).trans
        (congrArg (T.field (o.rot (A,B) v) g) hu)
    · simp only [Theory.vary, map_add, move_field W a hB _ hg, hu, hv, R A B hB,
        rot_par, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
        smul_add, Finset.sum_add_distrib]

/-- The covariance identity on single words extends linearly to their span. -/
theorem covariant (W : Wightman o T) (R : Rotates o T δ) (hq : ∀ α, Acts W (δ α) (Q α))
    (a : Space) (A : SL2) (α : Fin 2) (ψ : T.domain) (hψ : ψ ∈ T.words Set.univ) :
    move W a A (Q α ψ) = ∑ β, (A⁻¹).val α β • Q β (move W a A ψ) := by
  induction hψ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨w,Ω,hΩ,_,rfl⟩ := hψ
    obtain ⟨B,hB⟩ := Restrict.exists_conj A
    obtain ⟨u,hu,hv⟩ := move_word W R a hB Ω hΩ w
    obtain rfl : Ω = ⟨T.vacuum,W.vacuum_mem⟩ := Subtype.ext hΩ
    simp only [hu, hq _ _, hv]
  | zero => simp
  | add _ _ _ _ ha hb => simp only [map_add, ha, hb, smul_add, Finset.sum_add_distrib]
  | smul c _ _ ha =>
    rw [map_smul, map_smul, ha, Finset.smul_sum, map_smul]
    exact Finset.sum_congr rfl fun β _ => by rw [map_smul, smul_comm]

end Operator

open Operator

/-- The two word variations define charges satisfying the adjoint, commutator and covariance laws. -/
theorem operatorNode : OperatorNode := by
  intro adj V _ _ o T W δ h R
  have H := fun α => adj V o T W (δ α) (h α)
  choose Q Qstar hQ hQstar using fun α => pair W (δ α) (o.adjointVariation (δ α)) (H α)
  refine ⟨fun α => T.domain.subtype.comp (Q α), fun α => T.domain.subtype.comp (Qstar α),
    ⟨fun α => adjoint_span (hQ α) (hQstar α) (H α),
     fun α v f g hg ψ _ => variation (hQ α) v f g hg ψ,
     fun α v f g hg ψ _ => variation (hQstar α) v f g hg ψ, ?_⟩, ?_⟩
  · intro a A α ψ hψ χ hχ
    have e : χ = move W a A ψ := Subtype.ext hχ.symm
    subst χ
    have he := congrArg T.domain.subtype (covariant W R hQ a A α ψ hψ)
    rw [map_sum] at he
    simp only [map_smul] at he
    exact he
  · intro α w Ω hΩ
    obtain rfl : Ω = ⟨T.vacuum,W.vacuum_mem⟩ := Subtype.ext hΩ
    exact ⟨congrArg T.domain.subtype (hQ α w), congrArg T.domain.subtype (hQstar α w)⟩

end
end TargetReconstruction.Ward
