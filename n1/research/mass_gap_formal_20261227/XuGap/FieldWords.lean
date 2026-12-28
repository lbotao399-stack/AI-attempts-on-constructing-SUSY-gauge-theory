import XuGap.VacuumCountable

/-!
# A countable generating family for the multiplet used in the proof

Take all finite strings of charges, spacetime derivatives and
adjunction on the actual current, stress and anomaly components.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet G V τ} {U : SpinStress V} {M : V →ₛₗ[starRingEnd ℂ] V}

theorem countable_span {I : Type} [Countable I] (a : I → V) :
    countableFields (Submodule.span ℂ (range a)) := by
  let K := Submodule.span ℂ (range a)
  let b : I → K := fun i => ⟨a i,Submodule.subset_span (mem_range_self i)⟩
  refine ⟨range b,countable_range b,?_⟩
  apply Submodule.map_injective_of_injective K.injective_subtype
  rw [Submodule.map_subtype_top,Submodule.map_span,← Set.range_comp]
  rfl

def wordSpan {I A : Type} (s : I → V) (d : A → V → V) : Submodule ℂ V :=
  Submodule.span ℂ (range (fun p : List A × I => p.1.foldr d (s p.2)))

theorem wordSpan_seed {I A : Type} (s : I → V) (d : A → V → V) (i : I) :
    s i ∈ wordSpan s d := Submodule.subset_span ⟨([],i),rfl⟩

theorem wordSpan_action {I A : Type} (s : I → V) (d : A → V → V)
    {σ : ℂ →+* ℂ} (L : V →ₛₗ[σ] V) (a : A) (h : (L : V → V) = d a)
    (v : V) (hv : v ∈ wordSpan s d) : L v ∈ wordSpan s d := by
  unfold wordSpan at hv
  induction hv using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨⟨w,i⟩,rfl⟩ := hx
    rw [h]
    exact Submodule.subset_span ⟨(a::w,i),rfl⟩
  | zero => rw [map_zero]; exact (wordSpan s d).zero_mem
  | add _ _ _ _ x y => rw [map_add]; exact (wordSpan s d).add_mem x y
  | smul c _ _ x => rw [map_smulₛₗ]; exact (wordSpan s d).smul_mem _ x

structure FieldCore (F : PointMultiplet G V τ) (U : SpinStress V)
    (M : V →ₛₗ[starRingEnd ℂ] V) where
  K : Submodule ℂ V
  small : countableFields K
  axial : ∀ i j, F.J i j ∈ K
  stress : ∀ i j, U i j ∈ K
  anomaly : F.X ∈ K
  conjugate : F.Xstar ∈ K
  primitive : F.Bstar ∈ K
  charge : ∀ i x, x ∈ K → F.Q i x ∈ K
  bar : ∀ i x, x ∈ K → F.bar i x ∈ K
  deriv : ∀ i j x, x ∈ K → F.deriv i j x ∈ K
  star : ∀ x, x ∈ K → M x ∈ K

theorem PointMultiplet.small_core (F : PointMultiplet G V τ)
    (U : SpinStress V) (M : V →ₛₗ[starRingEnd ℂ] V) :
    Nonempty (FieldCore F U M) := by
  let s : SpinSlot ⊕ (SpinSlot × SpinSlot) ⊕ Fin 3 → V :=
    Sum.elim (fun p => F.J p.1 p.2) (Sum.elim (fun p => U p.1 p.2)
      (fun i => if i = 0 then F.X else if i = 1 then F.Xstar else F.Bstar))
  let d : Fin 2 ⊕ Fin 2 ⊕ SpinSlot ⊕ Unit → V → V :=
    Sum.elim (fun i => F.Q i) (Sum.elim (fun i => F.bar i)
      (Sum.elim (fun p => F.deriv p.1 p.2) (fun _ => M)))
  refine ⟨wordSpan s d,countable_span (I := List (Fin 2 ⊕ Fin 2 ⊕ SpinSlot ⊕ Unit) ×
    (SpinSlot ⊕ (SpinSlot × SpinSlot) ⊕ Fin 3)) (fun p => p.1.foldr d (s p.2)),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i j => wordSpan_seed s d (.inl (i,j))
  · exact fun i j => wordSpan_seed s d (.inr (.inl (i,j)))
  · exact wordSpan_seed s d (.inr (.inr 0))
  · exact wordSpan_seed s d (.inr (.inr 1))
  · exact wordSpan_seed s d (.inr (.inr 2))
  · exact fun i => wordSpan_action s d (F.Q i) (.inl i) rfl
  · exact fun i => wordSpan_action s d (F.bar i) (.inr (.inl i)) rfl
  · exact fun i j => wordSpan_action s d (F.deriv i j) (.inr (.inr (.inl (i,j)))) rfl
  · exact wordSpan_action s d M (.inr (.inr (.inr ()))) rfl

#print axioms XuGap.countable_span
#print axioms XuGap.wordSpan_seed
#print axioms XuGap.wordSpan_action
#print axioms XuGap.PointMultiplet.small_core

end XuGap
