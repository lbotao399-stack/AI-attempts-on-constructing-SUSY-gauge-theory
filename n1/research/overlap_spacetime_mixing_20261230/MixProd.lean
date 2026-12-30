import MixLocal

/-!
# The local span contains the identity and is closed under composition
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

theorem unit_poly (T : Theory) : (1 : Module.End ℂ T.U.smooth) ∈ localPoly T :=
  Submodule.subset_span ⟨[],by intro a ha; simp at ha,rfl⟩

theorem field_poly (T : Theory) (V : T.L) (f : Test) (a : HasCompactSupport f) :
    T.field V f ∈ localPoly T := by
  refine Submodule.subset_span ⟨[(V,f)],?_,by simp [word]⟩
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact a

theorem mul_poly {A B : Module.End ℂ T.U.smooth} (p : A ∈ localPoly T) (q : B ∈ localPoly T) :
    A * B ∈ localPoly T := by
  unfold localPoly at p q
  induction p using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,c,rfl⟩ := ha
    induction q using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨m,d,rfl⟩ := hb
      refine Submodule.subset_span ⟨l ++ m,?_,by simp [word]⟩
      intro p hp
      exact (List.mem_append.mp hp).elim (c p) (d p)
    | zero => rw [mul_zero]; exact (localPoly T).zero_mem
    | add a b _ _ i j => rw [mul_add]; exact (localPoly T).add_mem i j
    | smul c a _ i => rw [mul_smul_comm]; exact (localPoly T).smul_mem _ i
  | zero => rw [zero_mul]; exact (localPoly T).zero_mem
  | add a b _ _ i j => rw [add_mul]; exact (localPoly T).add_mem i j
  | smul c a _ i => rw [smul_mul_assoc]; exact (localPoly T).smul_mem _ i

#print axioms SpacetimeMixing.unit_poly
#print axioms SpacetimeMixing.field_poly
#print axioms SpacetimeMixing.mul_poly
end SpacetimeMixing
