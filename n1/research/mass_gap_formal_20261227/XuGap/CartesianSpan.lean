import XuGap.AngularMonomial

/-!
# All polynomial restrictions of degree at most d on the real sphere
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

variable {d m : ℕ} {f g : AngleTest}

abbrev AngleIndex (d : ℕ) := Σ m : Fin (d+1), Fin m.val → Fin 4

def indexedMonomial (d : ℕ) (a : AngleIndex d) : AngleTest := angleMonomial a.2

def cartesianSpan (d : ℕ) : Submodule ℂ AngleTest :=
  Submodule.span ℂ (range (indexedMonomial d))

theorem cartesianSpan_finite (d : ℕ) : FiniteDimensional ℂ (cartesianSpan d) :=
  FiniteDimensional.span_of_finite ℂ (finite_range (indexedMonomial d))

theorem cartesianSpan_reads (d : ℕ) : ReadsDegree d (cartesianSpan d) := by
  intro n hn σ
  exact Submodule.subset_span ⟨⟨⟨n,Nat.lt_succ_of_le hn⟩,σ⟩,rfl⟩

theorem cartesianSpan_le {D : Submodule ℂ AngleTest} (h : ReadsDegree d D) :
    cartesianSpan d ≤ D := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact h _ (Nat.le_of_lt_succ i.1.isLt) i.2

theorem cartesianSpan_mono (h : m ≤ d) : cartesianSpan m ≤ cartesianSpan d :=
  cartesianSpan_le fun n hn => cartesianSpan_reads _ n (hn.trans h)

theorem cartesianSpan_step (h : f ∈ cartesianSpan d) (j : Fin 4) :
    f * angleCoord j ∈ cartesianSpan (d+1) := by
  unfold cartesianSpan at h
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨i,rfl⟩ := he
    exact (cartesianSpan_reads (d+1)).next (Nat.le_of_lt_succ i.1.isLt) i.2 j
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ a

#print axioms XuGap.cartesianSpan_finite
#print axioms XuGap.cartesianSpan_reads
#print axioms XuGap.cartesianSpan_le
#print axioms XuGap.cartesianSpan_mono
#print axioms XuGap.cartesianSpan_step

end XuGap
