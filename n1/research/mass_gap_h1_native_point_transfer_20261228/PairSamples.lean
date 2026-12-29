import Mathlib.RingTheory.TensorProduct.Finite
import XuGap.CollisionWindow

/-! Choose finitely many actual ordered pairs. The two entries may share parameters. Passing to the tensor span retains this constraint. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped TensorProduct Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def pairSpan (S : Finset (V × V)) : Submodule ℂ (V ⊗[ℂ] V) :=
  Submodule.span ℂ ((fun p : V × V => p.1 ⊗ₜ[ℂ] p.2) '' (S : Set (V × V)))

theorem pair_samples (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (r : V → V → Prop) (h : ∀ v w, r v w → v ∈ W ∧ w ∈ W) :
    ∃ S : Finset (V × V), (∀ p ∈ S, r p.1 p.2) ∧
      S.card ≤ Module.finrank ℂ (W ⊗[ℂ] W) ∧
      ∀ v w, r v w → v ⊗ₜ[ℂ] w ∈ pairSpan S := by
  let ι := {p : V × V // r p.1 p.2}
  let z : ι → W ⊗[ℂ] W := fun p =>
    (⟨p.1.1, (h _ _ p.2).1⟩ : W) ⊗ₜ[ℂ] (⟨p.1.2, (h _ _ p.2).2⟩ : W)
  obtain ⟨κ,a,_,hs,hi⟩ := exists_linearIndependent' ℂ z
  have : Finite κ := Cardinal.mk_lt_aleph0_iff.mp
    (lt_of_le_of_lt hi.cardinalMk_le_finrank (Cardinal.nat_lt_aleph0 _))
  letI := Fintype.ofFinite κ
  let f : κ → V × V := fun i => (a i).1
  let S := Finset.univ.image f
  refine ⟨S,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact (a i).2
  · exact Finset.card_image_le.trans ((Finset.card_univ (α := κ)).le.trans hi.fintype_card_le_finrank)
  intro v w hv
  let L := TensorProduct.map W.subtype W.subtype
  have le : Submodule.span ℂ (Set.range z) ≤ (pairSpan S).comap L := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change L (z (a i)) ∈ pairSpan S
    change (f i).1 ⊗ₜ[ℂ] (f i).2 ∈ pairSpan S
    exact Submodule.subset_span ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i),rfl⟩
  exact le (Submodule.subset_span (Set.mem_range_self (f := z) (⟨(v,w),hv⟩ : ι)))

theorem pair_test {T : Type} [AddCommGroup T] [Module ℂ T] (B : V →ₗ[ℂ] V →ₗ[ℂ] T)
    (M : Submodule ℂ T) {S : Finset (V × V)} (h : ∀ p ∈ S, B p.1 p.2 ∈ M)
    {v w : V} (hv : v ⊗ₜ[ℂ] w ∈ pairSpan S) : B v w ∈ M := by
  have le : pairSpan S ≤ M.comap (TensorProduct.lift B) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    exact h p hp
  exact le hv

#print axioms XuGap.NativeSchwartz.pairSpan
#print axioms XuGap.NativeSchwartz.pair_samples
#print axioms XuGap.NativeSchwartz.pair_test
end XuGap.NativeSchwartz
