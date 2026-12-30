import SectorGap.TwoSpectra
import GoT.Proof.AdjointAlgebra
import GoT.Proof.RealFormDense

/-!
# Weak intertwiners must match the two vacua

Use only local vectors on both sides. In particular the bounded map
is not required to take any field domain into a field domain, and its
commutation with translation has not been assumed.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open GoT GoT.Theory LocalCommutant SpacetimeMixing
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right adjoint_adjoint)

namespace SectorGap.Intertwiner

variable {T S : Theory} {L : Type}

/-- The same generating labels in two theories, as sesquilinear forms. -/
def Weak (T S : Theory) (r : L → T.L) (s : L → S.L) (B : T.H →L[ℂ] S.H) : Prop :=
  ∀ V f g, HasCompactSupport (f : Test) → (∀ x, (g : Test) x = conj (f x)) →
    ∀ v ∈ T.localVectors, ∀ w ∈ S.localVectors,
    ⟪(w : S.H), B (T.field (r V) f v : T.H)⟫_ℂ =
      ⟪(S.field (S.star (s V)) g w : S.H), B (v : T.H)⟫_ℂ

variable {r : L → T.L} {s : L → S.L} {B : T.H →L[ℂ] S.H}

theorem Weak.reverse (b : Weak T S r s B) (g : SYM S) (σ : L → L)
    (tr : ∀ V, T.star (r V) = r (σ V)) (ts : ∀ V, S.star (s V) = s (σ V)) :
    Weak S T s r (adjoint B) := by
  intro V f k hf hk w hw v hv
  have eq : k = cj f := by ext x; exact hk x
  have kf : ∀ x, f x = conj (k x) := by intro x; rw [hk]; simp
  have hc : HasCompactSupport k := eq.symm ▸ compact_star f hf
  have t := b (σ V) k f hc kf v hv w hw
  have ss := (Proof.AdjointAlgebra Proof.RealFormDense S g).1
  rw [← tr, ← ts, ss] at t
  rw [adjoint_inner_right, adjoint_inner_right]
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) t.symm

/-- Translate a whole word against the bounded map. The resulting
vector is chosen once, independently of the translation. -/
theorem Weak.transfer (b : Weak T S r s B) (h : SYM T) (g : SYM S)
    (onto : Function.Surjective r) {l : List (T.L × Test)} (c : CompactWord (T := T) l)
    {w : S.U.smooth} (hw : Moving S w) :
    ∃ d : S.U.smooth, ∀ x,
      ⟪(S.U.move x w : S.H),B (T.U.move x (word T l T.Ω) : T.H)⟫_ℂ =
        ⟪(S.U.move x d : S.H),B (T.Ω : T.H)⟫_ℂ := by
  induction l generalizing w with
  | nil =>
    refine ⟨w,fun x => ?_⟩
    change ⟪(S.U.move x w : S.H),B (T.U.move x T.Ω : T.H)⟫_ℂ = _
    rw [Move.move_vac h]
  | cons a l ih =>
    have tail : CompactWord (T := T) l := fun p hp => c p (List.mem_cons_of_mem _ hp)
    have ca := c a (List.mem_cons_self ..)
    obtain ⟨V,e⟩ := onto a.1
    obtain ⟨d,k⟩ := ih tail (moving_field g (S.star (s V)) (compact_star _ ca) hw)
    refine ⟨d, fun x => ?_⟩
    change ⟪(S.U.move x w : S.H),
      B (T.U.move x (T.field a.1 a.2 (word T l T.Ω)) : T.H)⟫_ℂ = _
    rw [← k x, Move.move_field h, Move.move_field g, ← e]
    exact b V _ _ (OddLocal.compact_tr _ ca x) (by intro y; simp [cj_apply])
      _ (moving_word h tail x) _ (hw x)

/-- Translation covariance of the vacuum matrix coefficient is a
consequence of the two spectra. -/
theorem Weak.vacuum (b : Weak T S r s B) (h : SYM T) (g : SYM S)
    (onto : Function.Surjective r) :
    ∃ z : ℂ, z • (T.Ω : T.H) = adjoint B (S.Ω : S.H) := by
  refine Submodule.mem_span_singleton.mp (h.vacuum_unique _ fun x => ?_)
  let v := adjoint B (S.Ω : S.H)
  have eq : innerSL ℂ (T.U.trans x v) = innerSL ℂ v := by
    refine on_words h _ _ fun l c => ?_
    obtain ⟨d,e⟩ := b.transfer h g onto c (moving_vac g)
    have p (y : E4) : ⟪v,T.U.trans y (word T l T.Ω)⟫_ℂ =
        ⟪(d : S.H),S.U.trans (-y) (B (T.Ω : T.H))⟫_ℂ := by
      have k := e y
      rw [Move.move_vac g] at k
      rw [Move.inner_trans S.U (-y), neg_neg]
      unfold v
      rw [adjoint_inner_left]
      exact k
    have j := opposed h g _ _ _ _ p (-x)
    rw [Move.inner_trans,neg_neg] at j
    exact j
  exact ext_inner_right ℂ fun w => DFunLike.congr_fun eq w

/-- The local word spans are total, so a zero vacuum image suffices. -/
theorem Weak.zero (b : Weak T S r s B) (h : SYM T) (g : SYM S)
    (onto : Function.Surjective r) (e : B (T.Ω : T.H) = 0) : B = 0 := by
  refine on_words h _ _ fun l c => ?_
  have j : innerSL ℂ (B (word T l T.Ω)) = innerSL ℂ (0 : S.H) := by
    refine on_words g _ _ fun q cq => ?_
    obtain ⟨d,k⟩ := b.transfer h g onto c (moving_word g cq)
    have u : ⟪(S.U.trans 0 (word S q S.Ω)),B (T.U.trans 0 (word T l T.Ω))⟫_ℂ =
        ⟪S.U.trans 0 d, B (T.Ω : T.H)⟫_ℂ := k 0
    rw [Move.trans_zero,Move.trans_zero,e,inner_zero_right] at u
    rw [innerSL_apply,innerSL_apply,← inner_conj_symm,u,map_zero,inner_zero_left]
  exact ext_inner_right ℂ fun w => DFunLike.congr_fun j w

end SectorGap.Intertwiner
#print axioms SectorGap.Intertwiner.Weak.reverse
#print axioms SectorGap.Intertwiner.Weak.transfer
#print axioms SectorGap.Intertwiner.Weak.vacuum
#print axioms SectorGap.Intertwiner.Weak.zero
