import ChargeLimit.WordEvolution

/-! Equality of the lower Gram entries and generation, both tested
on finite sums, give the lower carrier on the very same Hilbert
space. No lift of representatives is assumed to be linear. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
variable {D₀ : Type} [AddCommGroup D₀] [Module ℂ D₀]
    {G₀ : Entries D₀} {S₀ : ℝ → Three → D₀ → D₀} {j : D₀ → D}

structure Generation (G₀ : Entries D₀) (G : Entries D) (j : D₀ → D) : Prop where
  compare : ∀ x y, G (j x) (j y) = G₀ x y
  generate : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ y, wordNorm G (x - j y) < ε

def Compatible (G : Entries D) (S₀ : ℝ → Three → D₀ → D₀)
    (S : ℝ → Three → D → D) (j : D₀ → D) : Prop :=
  ∀ t, 0 < t → ∀ a x, wordNorm G (S t a (j x) - j (S₀ t a x)) = 0

namespace Generation
variable (h : Generation G₀ G j) (C : Carrier G)
include h

lemma preserves (x y : D₀) :
    ⟪C.eval (j x),C.eval (j y)⟫_ℂ = G₀ x y :=
  (C.form _ _).trans (h.compare x y)

theorem dense : DenseRange (fun y => C.eval (j y)) := by
  intro v
  refine closure_minimal (s:=Set.range C.eval) ?_ isClosed_closure (C.words.total v)
  rintro _ ⟨x,rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨y,hy⟩ := h.generate x ε he
  refine ⟨C.eval (j y),⟨y,rfl⟩,?_⟩
  rw [dist_eq_norm,← map_sub,C.length]
  exact hy

def lower (h : Generation G₀ G j) (C : Carrier G) : D₀ →ₗ[ℂ] C.H where
  toFun x := C.eval (j x)
  map_add' x y := (h.dense C).eq_of_inner_right ℂ fun z => by
    rw [inner_add_right,h.preserves,h.preserves,h.preserves,map_add]
  map_smul' c x := (h.dense C).eq_of_inner_right ℂ fun z => by
    rw [RingHom.id_apply,inner_smul_right,h.preserves,h.preserves,map_smul]
    rfl

def carrier (h : Generation G₀ G j) (C : Carrier G) : Carrier G₀ where
  H := C.H
  words := ⟨h.lower C,h.dense C⟩
  form := h.preserves C

theorem step (k : Compatible G S₀ S j) (ht : 0 < t) (a : Three) (x : D₀) :
    C.eval (S t a (j x)) = (h.carrier C).eval (S₀ t a x) := by
  change C.eval (S t a (j x)) = C.eval (j (S₀ t a x))
  rw [← sub_eq_zero,← norm_eq_zero,← map_sub,C.length]
  exact k t ht a x

end Generation
end ChargeLimit.Heat
