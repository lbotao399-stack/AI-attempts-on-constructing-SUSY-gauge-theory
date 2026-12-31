import SectorGap.JetBest

/-!
# Equivariance of the closest lift

A symmetry can be complex linear or conjugate linear. Its square
on the finite null space is linear in both cases. Isometry makes
that restriction injective and hence surjective.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Jets

variable {σ : ℂ →+* ℂ} {T : Raw →ₛₗ[σ] Raw}

structure Stable (T : Raw →ₛₗ[σ] Raw) : Prop where
  homogeneous : ∀ k, ∀ P ∈ level k, T P ∈ level k
  grouped : ∀ k, ∀ P ∈ slice k, T P ∈ slice k
  classical : ∀ P ∈ classicalZero, T P ∈ classicalZero
  metric : ∀ P Q, pairing (T P) (T Q) = σ (pairing P Q)

theorem Stable.null (h : Stable T) (k : ℕ) {P : Raw} (d : P ∈ nulls k) : T P ∈ nulls k :=
  ⟨h.grouped k P d.1,h.classical P d.2⟩

variable [RingHomCompTriple σ σ (RingHom.id ℂ)]

theorem Stable.preimage (h : Stable T) (k : ℕ) {P : Raw} (d : P ∈ nulls k) :
    ∃ Q ∈ nulls k, T Q = P := by
  let S : nulls k →ₛₗ[σ] nulls k :=
    (T.comp (nulls k).subtype).codRestrict (nulls k) (fun P => h.null k P.property)
  let A : nulls k →ₗ[ℂ] nulls k := S.comp S
  haveI := nulls_finite k
  have m : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro Z a
    have u : T (T Z.val) = 0 := congrArg Subtype.val (show A Z = 0 from a)
    have b := h.metric (T Z.val) (T Z.val)
    rw [u,map_zero,h.metric] at b
    have c : σ (σ (pairing Z.val Z.val)) = RingHom.id ℂ (pairing Z.val Z.val) :=
      RingHomCompTriple.comp_apply
    exact Subtype.ext (definite Z.property.1 (b.trans c).symm)
  obtain ⟨Y,e⟩ := (LinearMap.injective_iff_surjective.mp m) ⟨P,d⟩
  exact ⟨T Y.val,h.null k Y.property,congrArg Subtype.val e⟩

theorem Stable.nearest (h : Stable T) {P Q : Raw} {k : ℕ} (a : Nearest k P Q) :
    Nearest k (T P) (T Q) := by
  refine ⟨h.grouped k _ a.inside,?_,fun Z d => ?_⟩
  · rw [← map_sub]
    exact h.classical _ a.same
  obtain ⟨Y,e,rfl⟩ := h.preimage k d
  rw [← map_sub,h.metric,a.perp _ e,map_zero]

theorem Stable.commute (h : Stable T) (P : Raw) : best (T P) = T (best P) := by
  induction mem_word P using Submodule.span_induction with
  | mem Q e =>
    obtain ⟨l,rfl⟩ := e
    exact (best_level (h.homogeneous _ _ (word_level l))).unique (h.nearest (best_word l))
  | zero => simp
  | add P Q _ _ a b => simp only [map_add,a,b]
  | smul c P _ a => simp only [map_smulₛₗ,RingHom.id_apply,a]

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.Stable.preimage
#print axioms SectorGap.LocalOrder.Jets.Stable.nearest
#print axioms SectorGap.LocalOrder.Jets.Stable.commute
